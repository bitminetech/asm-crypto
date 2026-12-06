import Proofs.Ed25519PublicKey.RISCV64PointMulLoop
import Proofs.Ed25519PublicKey.RISCV64PointMulCallArgs
import Proofs.Ed25519PublicKey.RISCV64PointTransfer
import Proofs.Ed25519PublicKey.PointLoop

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Ed25519.PublicKey (ExtendedPoint double add selectionBit prefixPoint)
open Crypto.Poly1305.RISCV64 (savedBase)

structure PointMulIterationGeometry (s : CPU) where
  beforeDouble : PointCoreInput .doubling (doubleEntry s)
  doubleFrame : PointCoreSaved .doubling (doubleEntry s)
  beforeAdd : PointCoreInput .addition (addEntry (mulDoubled s))
  addFrame : PointCoreSaved .addition (addEntry (mulDoubled s))
  accSafe : ∀ j : Fin 128,
    let p := s.reg 2#5 + BitVec.ofNat 64 j.val
    PointBodyProtected .addition (addEntry (mulDoubled s)) p ∧
      104 ≤ (p - savedBase (addEntry (mulDoubled s))).toNat
  noWrap : (s.reg 2#5).toNat + 128 < 2 ^ 64
  index : Fin 256
  indexReg : (mulSelected s).reg 18#5 = BitVec.ofNat 64 index.val

structure PointMulIterationResult (s out : CPU) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  point : (pointAt out (s.reg 2#5)).point =
    let doubled := double (pointAt s (s.reg 2#5)).point
    if scalarBit (mulAdded s) then add doubled (pointAt (mulDoubled s) (s.reg 2#5 + 256#64)).point else doubled

private theorem equalMemory (s t : CPU) (mem : t.mem = s.mem) (p : Addr) : pointAt t p = pointAt s p :=
  pointAt_agrees s t p (fun j => congrArg (fun m : Arm64.Memory => m.cells (p + BitVec.ofNat 64 j.val)) mem)

set_option maxRecDepth 8192 in
private theorem add_keeps_accumulator (d : CPU) (sp : Addr) (inv : PointCoreInput .addition (addEntry d))
    (away : ∀ j : Fin 128,
      let p := sp + BitVec.ofNat 64 j.val
      PointBodyProtected .addition (addEntry d) p ∧ 104 ≤ (p - savedBase (addEntry d)).toNat) :
    pointAt (pointReturned .addition (addEntry d)) sp = pointAt d sp := by
  apply pointAt_agrees d _ sp
  intro j
  let p := sp + BitVec.ofNat 64 j.val
  have safe := away j
  have arg := addEntry_args d
  exact (pointCore_outside .addition (addEntry d) inv p safe.1 safe.2).trans
    (congrArg (fun m : Arm64.Memory => m.cells p) arg.memory)

private theorem doubled_view (s : CPU) (inv : PointCoreInput .doubling (doubleEntry s))
    (frame : PointCoreSaved .doubling (doubleEntry s)) :
    (mulDoubled s).reg 2#5 = s.reg 2#5 ∧
      (pointAt (mulDoubled s) (s.reg 2#5)).point = double (pointAt s (s.reg 2#5)).point := by
  let e := doubleEntry s
  let out := mulDoubled s
  have args := doubleEntry_args s
  have frameView := pointCore_abi .doubling e inv frame
  have truth := pointCore_reference .doubling e inv
  change (pointAt out (e.reg 10#5)).point = double (pointAt e (e.reg 11#5)).point at truth
  rw [args.target, args.input, equalMemory s e args.memory (s.reg 2#5)] at truth
  exact ⟨frameView.stack.trans args.stack, truth⟩

private theorem added_view (s : CPU) (inv : PointCoreInput .addition (addEntry s))
    (frame : PointCoreSaved .addition (addEntry s)) :
    let out := pointReturned .addition (addEntry s)
    out.reg 2#5 = s.reg 2#5 ∧ (pointAt out (s.reg 2#5 + 128#64)).point =
      add (pointAt s (s.reg 2#5)).point (pointAt s (s.reg 2#5 + 256#64)).point := by
  let e := addEntry s
  let out := pointReturned .addition e
  have args := addEntry_args s
  have frameView := pointCore_abi .addition e inv frame
  have truth := pointCore_reference .addition e inv
  change (pointAt out (e.reg 10#5)).point = add (pointAt e (e.reg 11#5)).point (pointAt e (e.reg 12#5)).point at truth
  rw [args.target, args.left, args.right, equalMemory s e args.memory (s.reg 2#5),
    equalMemory s e args.memory (s.reg 2#5 + 256#64)] at truth
  exact ⟨frameView.stack.trans args.stack, truth⟩

private theorem selection_view (a : CPU) (noWrap : (a.reg 2#5).toNat + 128 < 2 ^ 64)
    (counter : Fin 256) (indexed : (selectLoop (maskRun a) 16).reg 18#5 = BitVec.ofNat 64 counter.val) :
    let final := afterScalarLatch (selectLoop (maskRun a) 16)
    final.reg 2#5 = a.reg 2#5 ∧ pointAt final (a.reg 2#5) =
      if scalarBit a then pointAt a (a.reg 2#5 + 128#64) else pointAt a (a.reg 2#5) := by
  let read := maskRun a
  let selected := selectLoop read 16
  let final := afterScalarLatch selected
  let sp := a.reg 2#5
  have probe : PointMaskResult a read := pointMask_effect a
  have ri : read.reg 7#5 = sp := probe.start
  have limit : read.reg 28#5 = read.reg 7#5 + 128#64 := by rw [probe.limit, probe.start]
  have fit : (read.reg 7#5).toNat + 128 < 2 ^ 64 := by rw [ri]; exact noWrap
  have sieve : PointSelectLoopView read selected 16 (scalarBit a) :=
    selectLoop_effect read (scalarBit a) probe.mask limit fit 16 (by decide)
  have choice := pointSelect_reference read (scalarBit a) probe.mask limit fit
  change pointAt selected (read.reg 7#5) = _ at choice
  rw [ri, equalMemory a read probe.memory sp, equalMemory a read probe.memory (sp + 128#64)] at choice
  have latch := scalarLoopLatch_effect selected counter indexed
  have finalMemory : final.mem = selected.mem := latch.2.2.1
  exact ⟨latch.2.2.2.trans (sieve.stack.trans probe.stack), (equalMemory selected final finalMemory sp).trans choice⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem merged_view (s d a final : CPU)
    (dSP : d.reg 2#5 = s.reg 2#5) (aSP : a.reg 2#5 = d.reg 2#5) (lastSP : final.reg 2#5 = a.reg 2#5)
    (dbl : (pointAt d (s.reg 2#5)).point = double (pointAt s (s.reg 2#5)).point)
    (sum : (pointAt a (d.reg 2#5 + 128#64)).point =
      add (pointAt d (d.reg 2#5)).point (pointAt d (d.reg 2#5 + 256#64)).point)
    (acc : pointAt a (s.reg 2#5) = pointAt d (s.reg 2#5))
    (selection : pointAt final (a.reg 2#5) = if scalarBit a then
      pointAt a (a.reg 2#5 + 128#64) else pointAt a (a.reg 2#5)) :
    final.reg 2#5 = s.reg 2#5 ∧ (pointAt final (s.reg 2#5)).point =
      let doubled := double (pointAt s (s.reg 2#5)).point
      if scalarBit a then add doubled (pointAt d (s.reg 2#5 + 256#64)).point else doubled := by
  rw [dSP, dbl] at sum
  rw [aSP, dSP] at selection
  refine ⟨lastSP.trans (aSP.trans dSP), ?_⟩
  rw [selection]
  cases scalarBit a
  · simpa only [Bool.false_eq_true, if_false, acc] using dbl
  · exact sum

set_option maxRecDepth 8192 in
theorem mulIteration_reference (s : CPU) (inv : PointMulIterationGeometry s) :
    PointMulIterationResult s (mulIteration s) := by
  let d := mulDoubled s
  let a := mulAdded s
  have doubled := doubled_view s inv.beforeDouble inv.doubleFrame
  have added := added_view d inv.beforeAdd inv.addFrame
  have acc := add_keeps_accumulator d (s.reg 2#5) inv.beforeAdd inv.accSafe
  have valid : (a.reg 2#5).toNat + 128 < 2 ^ 64 := by
    rw [show a.reg 2#5 = d.reg 2#5 from added.1, show d.reg 2#5 = s.reg 2#5 from doubled.1]
    exact inv.noWrap
  have selected := selection_view a valid inv.index inv.indexReg
  have result := merged_view s d a (mulIteration s) doubled.1 added.1 selected.1 doubled.2 added.2 acc selected.2
  exact ⟨result.1, result.2⟩

end Crypto.Ed25519.PublicKey.RISCV64
