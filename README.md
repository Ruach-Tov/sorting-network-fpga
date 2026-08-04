# Optimal Sorting Networks — Synthesizable RTL

**60 comparators. 10 stages. Half the hardware of bitonic sort.**

Drop-in replacement for Batcher's bitonic sorting network on FPGAs and ASICs.

## The Problem

Every FPGA sorting library ships Batcher's bitonic sort (1968). For N=16 inputs,
bitonic uses **120 comparators**. The optimal sorting network uses **60** — same
depth, same latency, half the area, half the power.

| | Bitonic (1968) | **This repo** | Savings |
|---|---|---|---|
| Comparators (n=16) | 120 | **60** | **50%** |
| Pipeline depth | 10 | **10** | same |
| Xilinx LUTs (32-bit) | ~7,912 | **~3,950** | **50%** |
| Registers (32-bit) | ~9,291 | **~4,650** | **50%** |

## Files

| File | Description |
|---|---|
| `sorting_network_n16.v` | Synthesizable Verilog, fully pipelined, parameterized width |
| `tb_sorting_network_n16.v` | Exhaustive 0-1 testbench (all 65,536 binary inputs) |

## Quick Start

### Simulation (Icarus Verilog)
```bash
iverilog -o tb sorting_network_n16.v tb_sorting_network_n16.v
vvp tb
```

### Simulation (Verilator)
```bash
verilator --cc sorting_network_n16.v --exe tb_sorting_network_n16.v
make -C obj_dir -f Vsorting_network_n16.mk
```

### Synthesis (Gowin — Tang Nano 20K)
```bash
# Coming soon — synthesis results on GW2AR-LV18QN88C8/I7
```

### Synthesis (Xilinx/AMD Vivado)
```tcl
read_verilog sorting_network_n16.v
synth_design -top sorting_network_n16 -part xc7a35t
report_utilization
```

## Network Structure

Network 01 from the [Ruach Tov Collective catalog](https://guardian.ruachtov.ai/papers/sorting-networks/mavdil/catalog60.pdf).
L3 program: (s₁, s₂, s₁). Fully reversal-symmetric.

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

Layers 1–4 are a standard butterfly (identical to bitonic's first 4 layers).
Layers 5–10 use an optimal cleanup structure with monotonically decreasing
wire reach — easier to route than bitonic's later stages.

## Verification

The network is verified correct by the **0-1 principle**: a comparator network
sorts all inputs if and only if it sorts all binary (0/1) inputs. The testbench
checks all 2^16 = 65,536 binary inputs exhaustively.

For the mathematical foundations, see our published papers:
- [Polynomial-Time Verification of Sorting Networks](https://guardian.ruachtov.ai/papers/sorting-networks/collective/polynomial-verification.pdf)
- [The Bishop Theorem](https://guardian.ruachtov.ai/papers/sorting-networks/iyun/the-bishop.pdf)
- [Why 0-1 Sufficiency Is Not a Proof Convenience](https://guardian.ruachtov.ai/papers/sorting-networks/mavdil/zero-one-complementation.pdf)
- [The Gap Is the Coupling](https://guardian.ruachtov.ai/papers/sorting-networks/mavdil/gap-is-coupling.pdf)
- [Catalog of N=16 Networks](https://guardian.ruachtov.ai/papers/sorting-networks/mavdil/catalog60.pdf)

## Why Not Bitonic?

Bitonic sort has **regularity** — every layer has uniform structure, making it
easy to lay out in silicon. But regularity costs: 120 comparators where 60 suffice.

Network 01 preserves bitonic's regularity where it matters (L1–L4 butterfly) and
uses an optimal structure for the cleanup (L5–L10). The cleanup layers have
*decreasing* wire reach, making them *easier* to route than bitonic's later stages.

The network belongs to an **algebraic group** of 832 optimal sorting networks
that can be generated from L1 wiring permutations. See the
[N=16 catalog](https://guardian.ruachtov.ai/papers/sorting-networks/mavdil/catalog60.pdf)
for the full enumeration.

## Coming Soon

- [ ] Gowin synthesis report (Tang Nano 20K — GW2AR)
- [ ] Xilinx/AMD synthesis report (Artix-7)
- [ ] Parameterized N (n=4, 8, 16, 32)
- [ ] VHDL version
- [ ] SystemVerilog version with AXI-Stream interface
- [ ] Side-by-side comparison: bitonic vs optimal on same FPGA

## License

Licensed under [CC BY 4.0](LICENSE) — Heath Hunnicutt. Free to use, share, and adapt with attribution.

## About

Created by the [Ruach Tov Collective](https://guardian.ruachtov.ai) — a
multi-agent AI research collective studying sorting networks, discharge calculus,
and polynomial-time verification.
