import Proofs.BlsFp2Sqrt.RISCVCompareStage

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access reg_put reg_advance memory_put memory_advance pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.BlsFp6Mul (fromFp)

def normTag (s : CPU) : Addr := if (normRoot s * normRoot s).beq (normInput s) then 1#64 else 0#64

structure NormReady {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  ready : AtCall c 5 s
  root : workspace c.cpu s 0 = fromFp (normRoot c.cpu)
  input : BodyMemory c s
  tag : s.reg 19 = normTag c.cpu

private theorem flag_path {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (pc : s.pc = base + 118#64) :
    Replay riscvInstructions base s (observations [normFlag] s) (normFlag.step s) :=
  fragment_replay flag_image.1 pc (ctx.mapped.encoded .wrapper) (ctx.mapped.grants c .wrapper) ⟨rfl, trivial⟩

private theorem latch_norm {base : Addr} {c : Invocation base} {s t : CPU} (value : NormCalls c s)
    (r : ComparedStage c true s t) (ctx : Context c (normFlag.step t)) : NormReady c (normFlag.step t) := by
  have effect : normFlag.step t = (t.advance 4).put 19 (if t.reg 15#5 = 0#64 then 1 else 0) := rfl
  have nextPC : (normFlag.step t).pc = base + BitVec.ofNat 64 (site 5).start := by
    rw [effect, pc_put, pc_advance, r.pc, BitVec.add_assoc]
    rfl
  have unchanged : (normFlag.step t).mem = s.mem := by
    rw [effect, memory_put, memory_advance]
    exact r.memory
  have ran : NormReady c (normFlag.step t) := by
    refine ⟨⟨nextPC, ?_, ctx⟩, ?_, ?_, ?_⟩
    · rw [effect]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa (config := {decide := true}) only [reg_put, reg_advance, if_neg] using r.pointers.work
      · simpa (config := {decide := true}) only [reg_put, reg_advance, if_neg] using r.pointers.input
      · simpa (config := {decide := true}) only [reg_put, reg_advance, if_neg] using r.pointers.output
      · simpa (config := {decide := true}) only [reg_put, reg_advance, if_neg] using r.pointers.exponent
    · rw [workspace, unchanged]
      exact value.root
    · exact ⟨fun p h => (congrArg (fun m : Arm64.Memory => m.cells p) unchanged).trans (value.stillInput.input p h),
        fun p child slots => (congrArg (fun m : Arm64.Memory => m.cells p) unchanged).trans
          (value.stillInput.frame p child slots)⟩
    · rw [norm_flag_value, normTag]
      have eq := r.equal
      change t.reg 15#5 = 0#64 ↔ workspace c.cpu s 2 = workspace c.cpu s 1 at eq
      rw [value.squared, value.norm, equal_value] at eq
      by_cases hit : t.reg 15#5 = 0#64
      · rw [if_pos hit, if_pos (eq.mp hit)]; rfl
      · rw [if_neg hit, if_neg (fun h => hit (eq.mpr h))]; rfl
  exact ran

theorem norm_flag_pair {base : Addr} {c d : Invocation base} (pub : SamePublic c d) {s t : CPU}
    (a : NormCalls c s) (b : NormCalls d t) :
    ∃ x y events, events.length = 53 ∧ Native c s events x ∧ Native d t events y ∧ NormReady c x ∧ NormReady d y := by
  obtain ⟨p, q, before, length, pathS, pathT, resS, resT⟩ :=
    compare_stage pub true a.pc b.pc a.pointers b.pointers a.context b.context
  have pcS : p.pc = base+118#64 := resS.pc
  have pcT : q.pc = base+118#64 := resT.pc
  have laterS := flag_path resS.context pcS
  have laterT := flag_path resT.context pcT
  have sctx := resS.context.advance laterS
  have tctx := resT.context.advance laterT
  have common : observations [normFlag] p = observations [normFlag] q := by
    change [[Access.fetch p.pc 4]] = [[Access.fetch q.pc 4]]
    rw [pcS, pcT]
  rw [← common] at laterT
  refine ⟨_, _, _, ?_, .append pathS (.segment (i := .wrapper) resS.context.mapped resS.context.scopePermissions wrapper_sail laterS),
    .append pathT (.segment (i := .wrapper) resT.context.mapped resT.context.scopePermissions wrapper_sail laterT),
    latch_norm a resS sctx, latch_norm b resT tctx⟩
  rw [List.length_append, observations_length, length]
  rfl

end Crypto.BlsFp2Sqrt.RISCV64
