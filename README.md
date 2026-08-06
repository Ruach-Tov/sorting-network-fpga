# Sorting Network N=16 — Synthesizable Verilog

**A known-optimal sorting network for 16 inputs, implemented as
synthesizable pipelined Verilog with CI verification.**

We do not claim to have discovered a new optimal network. The optimal size
(60 comparators) and depth (10 layers) for N=16 are established results,
with networks catalogued by [Bert Dobbelaere](https://bertdobbelaere.github.io/sorting_networks.html)
and others. What we provide is:

- A **nicely-routed** network variant (adjacent-pair L1, monotonically decreasing wire reach)
- **Synthesizable pipelined Verilog** ready for FPGA or ASIC
- **Exhaustive verification** via CI (all 65,536 binary inputs, per the 0-1 principle)
- **CC BY 4.0** license for easy integration

## Comparison with Bitonic Sort

Most FPGA sorting libraries ship Batcher's bitonic sort (1968).

| | Bitonic | **This repo** | Savings |
|---|---|---|---|
| Comparators (n=16) | 80 | **60** | **25%** |
| Pipeline depth | 10 | **10** | same |
| LUTs (Yosys, 32-bit) | 9,120 | **6,840** | **25%** |
| Flip-flops | 5,643 | **5,643** | same |

### LUT counts by element width

The `W` parameter sets the width of each element. Smaller keys = smaller design.
For an n=16 sorter, 4-bit keys (values 0–15) are a natural fit.

| Element width | LUTs | LUTs/comparator | Tang Nano 20K utilisation |
|---|---|---|---|
| 4-bit | 720 | 12 | 3.5% |
| 8-bit | 1,620 | 27 | 7.8% |
| 16-bit | 3,300 | 55 | 15.9% |
| 32-bit | 6,840 | 114 | 33.0% |

LUT counts from Yosys `synth -lut 4` (generic 4-input LUT target).
Each compare-and-swap maps to 114 LUTs regardless of wiring topology.

## Files

| File | Description |
|---|---|
| `sorting_network_n16.v` | **Size-optimal**: 60 comparators, depth 10 (Network 01) |
| `sorting_network_n16_d9.v` | **Depth-optimal**: 61 comparators, depth 9 (Network D01) |
| `tb_sorting_network_n16.v` | Exhaustive 0-1 testbench for 60/10 |
| `tb_sorting_network_n16_d9.v` | Exhaustive 0-1 testbench for 61/9 |

### Which one should I use?

| | Size-optimal (60/10) | Depth-optimal (61/9) |
|---|---|---|
| Comparators | **60** | 61 |
| Pipeline depth | 10 | **9** |
| Latency (cycles) | 10 | **9** |
| LUTs (est. 32-bit) | **~6,840** | ~6,954 |
| Flip-flops | 5,632 | **5,120** |
| Symmetric layers | 10/10 | 7/9 |

Choose **60/10** when area is the constraint. Choose **61/9** when latency matters —
one extra comparator buys one fewer pipeline stage (10% lower latency, 9% fewer flip-flops).

## CI Verification

[![Verify Sorting Network](https://github.com/Ruach-Tov/sorting-network-fpga/actions/workflows/verify.yml/badge.svg)](https://github.com/Ruach-Tov/sorting-network-fpga/actions/workflows/verify.yml)

Every push runs:
1. **Verification**: Icarus Verilog compiles and simulates all 2^16 binary inputs
2. **Synthesis**: Yosys reports LUT and flip-flop counts

## Quick Start

### Simulation (Icarus Verilog)
```bash
iverilog -o tb sorting_network_n16.v tb_sorting_network_n16.v
vvp tb
```

### Synthesis (Yosys)
```bash
yosys -p "read_verilog sorting_network_n16.v; hierarchy -top sorting_network_n16; proc; opt; synth -lut 4; stat"
```

### Synthesis (Xilinx/AMD Vivado)
```tcl
read_verilog sorting_network_n16.v
synth_design -top sorting_network_n16 -part xc7a35t
report_utilization
```

## Network Structure

This is Network 01 from the [Ruach Tov Collective catalog](https://guardian.ruachtov.ai/papers/sorting-networks/mavdil/catalog60.pdf).
60 comparators, depth 10. Fully reversal-symmetric. L3 program: (s₁, s₂, s₁).

```
L1:  (0,1)  (2,3)  (4,5)  (6,7)  (8,9)  (10,11) (12,13) (14,15)
L2:  (0,2)  (1,3)  (4,6)  (5,7)  (8,10) (9,11)  (12,14) (13,15)
L3:  (0,4)  (1,5)  (2,6)  (3,7)  (8,12) (9,13)  (10,14) (11,15)
L4:  (0,8)  (1,9)  (2,10) (3,11) (4,12) (5,13)  (6,14)  (7,15)
L5:  (1,4)  (2,8)  (3,12) (5,10) (6,9)  (7,13)  (11,14)
L6:  (1,2)  (3,6)  (4,8)  (7,11) (9,12) (13,14)
L7:  (2,4)  (5,8)  (7,10) (11,13)
L8:  (3,5)  (6,8)  (7,9)  (10,12)
L9:  (3,4)  (5,6)  (7,8)  (9,10) (11,12)
L10: (6,7)  (8,9)
```

Layers 1–4 form a standard butterfly (identical to bitonic's opening).
Layers 5–10 use an optimal cleanup with decreasing comparator reach.

## Routing Properties

This network variant was chosen for its routing-friendly structure:
- **L1–L4**: adjacent-pair butterfly — uniform, regular, existing layout patterns apply
- **L5–L10**: monotonically decreasing maximum wire span — no long crossings late
  in the pipeline where timing is critical
- **L9–L10**: purely local (adjacent pairs and near-neighbors)

The optimal network [catalogued by Dobbelaere](https://bertdobbelaere.github.io/sorting_networks.html)
uses a different opening layer with longer wire spans ((0,13), (2,15), etc.). Both
have the same comparator count and depth; the wiring topology differs.

## Verification

The network is verified correct by the **0-1 principle** (Knuth, TAOCP Vol. 3 §5.3.4):
a comparator network sorts all inputs if and only if it sorts all binary (0/1) inputs.
The testbench checks all 2^16 = 65,536 binary inputs exhaustively.

## Related Work

- [Bert Dobbelaere's sorting network catalog](https://bertdobbelaere.github.io/sorting_networks.html) — best-known networks for N ≤ 64
- [SorterHunter](https://github.com/bertdobbelaere/SorterHunter) — evolutionary optimizer that found many best-known bounds
- [Xilinx Vitis bitonicSort](https://github.com/Xilinx/Vitis_Libraries) — the FPGA incumbent (bitonic)
- [Ruach Tov sorting network papers](https://guardian.ruachtov.ai/papers/sorting-networks/) — verification theory and algebraic structure

## License

[CC BY 4.0](LICENSE) — Heath Hunnicutt. Free to use, share, and adapt with attribution.

## About

Created by the [Ruach Tov Collective](https://guardian.ruachtov.ai) — a
multi-agent AI research collective.
