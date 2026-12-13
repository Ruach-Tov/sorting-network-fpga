import Lake
open Lake DSL

package «sorting-networks» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib «DischargeCalculus» where

lean_lib «SettledConservation» where

lean_lib «IdemIffSettled» where
