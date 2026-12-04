import Proofs.X25519.RISCV64AffineBody
import Proofs.X25519.RISCV64PublicRound
import Proofs.X25519.RISCV64PublicInverse

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Invert.RISCV64 (TableLoaded boundary_count boundaryEvents)
open Crypto.Poly1305.RISCV64 (execute)

theorem LoopRun.ended {base : Addr} {key n : Nat} {s out : CPU} {prior last : Bool}
    (path : LoopRun base key n prior s last out) :
    out.pc = base + 404#64 ∧ out.reg 20 = BitVec.ofNat 64 last.toNat := by
  induction path with
  | last step => exact ⟨step.pc, step.prior⟩
  | more _ _ _ ih => exact ih

private theorem final_mask_positions {base : Addr} {s : CPU} {last : Bool}
    (pc : s.pc = base + 404#64) (bit : s.reg 20 = BitVec.ofNat 64 last.toNat) :
    (finalMask.step s).pc = base + BitVec.ofNat 64 (prepareOffset 20) ∧ (finalMask.step s).reg 2 = s.reg 2 := by
  rw [final_mask s last bit]
  constructor
  · change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · simp (config := {decide := true}) [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

private theorem reduction_events_agree {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2 = t.reg 2) :
    symbolicTrace loadProduct s ++ symbolicTrace reductionProgram (run loadProduct s) =
      symbolicTrace loadProduct t ++ symbolicTrace reductionProgram (run loadProduct t) := by
  have load := fixed_trace (regs := [2#5]) (ops := loadProduct) (off := 446) (by decide +kernel)
    (by decide +kernel) pc (fun r h => by have eq := List.mem_singleton.mp h; subst r; exact stack)
  have pos : (run loadProduct s).pc = (run loadProduct t).pc := by
    rw [(load_product s).2.2.2.2, (load_product t).2.2.2.2, pc]
  have reduce := pure_trace_agrees (ops := reductionProgram) (off := 454) (by decide +kernel) pos
    (no_memory (by decide +kernel))
  rw [load, reduce]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem AffineBody.paired {base : Addr} {s t outA outB : CPU} {scalarA scalarB uA uB : FieldElement}
    (a : AffineBody base s outA scalarA uA) (b : AffineBody base t outB scalarB uB)
    (aStart : LoopHead base (decodeScalar scalarA) 254 false s)
    (bStart : LoopHead base (decodeScalar scalarB) 254 false t)
    (align : base.toNat % 8 = 0) (sp : s.reg 2 = t.reg 2)
    (imA : NativeImages base s) (imB : NativeImages base t) (areaA : InverseArea s) (areaB : InverseArea t)
    (tableA : TableLoaded (inverseBase base) s.mem) (tableB : TableLoaded (inverseBase base) t.mem) :
    ∃ events, NativePath base s events outA ∧ NativePath base t events outB ∧ events.length ≤ 1350000 := by
  have even : base.toNat % 2 = 0 := by omega
  obtain ⟨aLadder, aSwap, aInv, aProd, aLast, aLoop, aExchange, aInverse, aMul, aProgram, aDone⟩ := a.parts
  obtain ⟨bLadder, bSwap, bInv, bProd, bLast, bLoop, bExchange, bInverse, bMul, bProgram, bDone⟩ := b.parts
  obtain ⟨_, loopA, loopB, loopCount⟩ := aLoop.paired bLoop (by decide) aStart bStart even sp imA imB areaA areaB
  have loopImagesA := loopA.images imA
  have loopImagesB := loopB.images imB
  have loopAreaA := areaA.keep loopA aLoop.stack
  have loopAreaB := areaB.keep loopB bLoop.stack
  obtain ⟨posA, bitA⟩ := aLoop.ended
  obtain ⟨posB, bitB⟩ := bLoop.ended
  obtain ⟨atA, spA⟩ := final_mask_positions posA bitA
  obtain ⟨atB, spB⟩ := final_mask_positions posB bitB
  have markA := top_fragment (ops := [finalMask]) (by decide +kernel) posA (loopImagesA.grants .top even)
    (by exact ⟨rfl, trivial⟩)
  have markB := top_fragment (ops := [finalMask]) (by decide +kernel) posB (loopImagesB.grants .top even)
    (by exact ⟨rfl, trivial⟩)
  have sameMarked := spA.trans (aLoop.stack.trans (sp.trans (spB.trans bLoop.stack).symm))
  obtain ⟨_, swapA, swapB, swapCount⟩ := aExchange.paired bExchange atA atB even sameMarked
    (markA.images loopImagesA) (markB.images loopImagesB)
    (loopAreaA.keep markA spA) (loopAreaB.keep markB spB) rfl rfl rfl
  have pathA := loopA.append (markA.append swapA)
  have pathB := loopB.append (markB.append swapB)
  have swapSP_A := (aExchange.saved 2 (by simp [holdsWorkRegister])).trans (spA.trans aLoop.stack)
  have swapSP_B := (bExchange.saved 2 (by simp [holdsWorkRegister])).trans (spB.trans bLoop.stack)
  have sameSwap := swapSP_A.trans (sp.trans swapSP_B.symm)
  have inverseA : aSwap.pc = base + 428#64 := by rw [aExchange.ret, BitVec.add_assoc]; rfl
  have inverseB : bSwap.pc = base + 428#64 := by rw [bExchange.ret, BitVec.add_assoc]; rfl
  have invA := inverse_replayed aInverse inverseA even (pathA.images imA)
  have invB := inverse_replayed bInverse inverseB even (pathB.images imB)
  have invSame := inverse_events_agree inverseA inverseB align sameSwap
    (pathA.images imA) (pathB.images imB) (areaA.keep pathA swapSP_A) (areaB.keep pathB swapSP_B)
    (table_after pathA tableA) (table_after pathB tableB)
  have beforeA := pathA.append invA
  have beforeB := pathB.append invB
  have imagesA := beforeA.images imA
  have imagesB := beforeB.images imB
  have invSP_A := aInverse.stack.trans swapSP_A
  have invSP_B := bInverse.stack.trans swapSP_B
  have sameInv := invSP_A.trans (sp.trans invSP_B.symm)
  have mulPcA : aInv.pc = base + BitVec.ofNat 64 (prepareOffset finalMulSite) := aInverse.pc
  have mulPcB : bInv.pc = base + BitVec.ofNat 64 (prepareOffset finalMulSite) := bInverse.pc
  have multA := call_field_native mulPcA (imagesA.grants .top even) (imagesA.fields even) (areaA.keep beforeA invSP_A)
    (job := .mul .temp .x2 .temp) rfl
  have multB := call_field_native mulPcB (imagesB.grants .top even) (imagesB.fields even) (areaB.keep beforeB invSP_B)
    (job := .mul .temp .x2 .temp) rfl
  have mulA : NativePath base aInv (fieldEvents finalMulSite (.mul .temp .x2 .temp) aInv) aProd := aProgram ▸ multA
  have mulB : NativePath base bInv (fieldEvents finalMulSite (.mul .temp .x2 .temp) bInv) bProd := bProgram ▸ multB
  have mulSame := field_events_agree mulPcA mulPcB sameInv (job := .mul .temp .x2 .temp) rfl
  have beforeRedA := beforeA.append mulA
  have beforeRedB := beforeB.append mulB
  have aProdPC : aProd.pc = base + 446#64 := by rw [aMul.ret, BitVec.add_assoc]; rfl
  have bProdPC : bProd.pc = base + 446#64 := by rw [bMul.ret, BitVec.add_assoc]; rfl
  have aProdSP := (aMul.saved 2 (by simp [holdsWorkRegister])).trans invSP_A
  have bProdSP := (bMul.saved 2 (by simp [holdsWorkRegister])).trans invSP_B
  have reduceA := reduce_product_replay aProdPC even (beforeRedA.images imA) (areaA.keep beforeRedA aProdSP)
  have reduceB := reduce_product_replay bProdPC even (beforeRedB.images imB) (areaB.keep beforeRedB bProdSP)
  have reduceSame := reduction_events_agree (aProdPC.trans bProdPC.symm) (aProdSP.trans (sp.trans bProdSP.symm))
  have markSame : symbolicTrace [finalMask] aLadder = symbolicTrace [finalMask] bLadder := by
    change [[Access.fetch aLadder.pc 4]] = [[Access.fetch bLadder.pc 4]]
    rw [posA, posB]
  rw [aDone, bDone]
  refine ⟨_, beforeRedA.append reduceA, ?_, ?_⟩
  · rw [markSame, invSame, mulSame, reduceSame]
    exact beforeRedB.append reduceB
  · simp only [List.length_append, symbolic_trace_count, List.length_cons, List.length_nil]
    have invCount := boundary_count (called inverseSite aSwap)
    have invPrefix := call_count inverseSite aSwap
    have mulCount := field_count finalMulSite (.mul .temp .x2 .temp) aInv
    have redBound : loadProduct.length + reductionProgram.length ≤ 100 := by decide +kernel
    omega

end Crypto.X25519.Ladder.RISCV64
