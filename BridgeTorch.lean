module

public import BridgeTorch.Defs
public import BridgeTorch.Basic
public import BridgeTorch.CapacityTwo
public import BridgeTorch.StarGraph
public import BridgeTorch.CapacityThreeInit
public import BridgeTorch.CapacityThree

@[expose] public section

/-!
# BridgeTorch

Root library module for the formalization of Thang Pang Ern and Gerard Sayson,
*"Some Generalizations of the Bridge and Torch Problem,"*
*Journal of Integer Sequences*, Vol. 29 (2026), Article 26.5.6 (`arXiv:2608.05190`).

Exports shared definitions (`BridgeTorch.Defs`), shared infrastructure
(`BridgeTorch.Basic`), capacity-two proofs (`BridgeTorch.CapacityTwo`), star-graph
proofs (`BridgeTorch.StarGraph`), capacity-three base cases and LP dual framework
(`BridgeTorch.CapacityThreeInit`), and capacity-three asymptotic optimal schedules
(`BridgeTorch.CapacityThree`).
-/
