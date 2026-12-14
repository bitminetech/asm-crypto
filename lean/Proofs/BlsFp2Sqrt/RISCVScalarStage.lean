import Proofs.BlsFp2Sqrt.RISCVScalarPublic

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.BlsFp2Inverse.RISCV64 (mulCode multiply_kept)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (observations runDecoded run_core)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Inverse.RISCV64 (Kept abiRegs keeping_run even_offset)
open Crypto.Kzg.FrMul.RISCV64 (savedMemory save_outside)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion)

structure ScalarResult {base : Addr} (c : Invocation base) (i : Site) (before out : CPU) (value : Nat) : Prop where
  numerical : (readLimbs out.mem (slot c.cpu (destination i)).base).value = value
  pc : out.pc = resume i base
  pointers : Pointers c out
  kept : Kept before out
  frame : ∀ p, ¬(childFrame c.cpu).Contains p → ¬(slot c.cpu (destination i)).Contains p →
    out.mem.cells p = before.mem.cells p

private theorem resume_aligned {base : Addr} (c : Invocation base) (i : Site) :
    (resume i base).toNat % 2 = 0 :=
  even_offset _ _ (c.alignedCode .wrapper) (by fin_cases i <;> decide)

private theorem finish_pointers {base : Addr} {c : Invocation base} {s out : CPU}
    (p : Pointers c s) (sp : out.reg 2#5 = s.reg 2#5) (kept : Kept s out) : Pointers c out :=
  ⟨sp.trans p.work, (kept 18 (by decide)).trans p.input,
    (kept 9 (by decide)).trans p.output, (kept 21 (by decide)).trans p.exponent⟩

set_option maxRecDepth 16000 in
theorem multiply_stage {base : Addr} {c : Invocation base} {i : Site} {s entry : CPU}
    (kind : (site i).routine = .multiply) (enter : Entered c i s entry) (ctx : Context c entry)
    (reduced : (readLimbs entry.mem (entry.reg 11#5)).value < modulus) :
    let out := runDecoded mulCode entry
    Native c entry (observations mulCode entry) out ∧ Context c out ∧
      ScalarResult c i entry out
        (BlsFpMul.referenceValue (readLimbs entry.mem (entry.reg 10#5)).value (readLimbs entry.mem (entry.reg 11#5)).value) := by
  have operands := scalar_at enter (.inl kind)
  have pc : entry.pc = multiplyAt base := by
    rw [enter.target, kind]; rfl
  have foot := multiply_footprints operands (.inl kind) enter.pointers.work pc
  obtain ⟨answer, path, context, result, arithmetic⟩ :=
    multiply_step c pc ctx (multiply_grants operands ctx enter.pointers.work pc) foot reduced
  let out := runDecoded mulCode entry
  have written : out.mem = BlsFpNeg.ARM64.writeWords (savedMemory entry) (entry.reg 12) answer := result.memory
  have valid : (fieldRegion (entry.reg 12)).Valid := foot.result
  have stores : FieldWrite (savedMemory entry) out.mem (entry.reg 12) answer :=
    written.symm ▸ FieldWrite.of_store _ _ _ valid
  have sameOut : out = Crypto.Poly1305.RISCV64.execute BlsFpMul.RISCV64.StandardCall.stagedCode entry := run_core _ _
  have kept := multiply_kept entry answer foot (sameOut ▸ result)
  have returned : out.pc = entry.reg 1#5 &&& ~~~(1 : Addr) := result.pc
  rw [enter.link] at returned
  have back := returned.trans (Crypto.Poly1305.RISCV64.align_link _ (resume_aligned c i))
  have frameAddress := multiplier_frame enter.pointers.work
  refine ⟨path, context, ?_, back, finish_pointers enter.pointers result.stack kept, kept, ?_⟩
  · have limbs : (readLimbs out.mem (entry.reg 12)).value = answer.value := congrArg Words.value stores.result
    rw [operands.dst] at limbs
    exact limbs.trans arithmetic
  · intro p child dst
    have apart : ¬(fieldRegion (entry.reg 12)).Contains p := by
      unfold fieldRegion
      rw [operands.dst]
      exact dst
    exact (stores.outside p apart).trans
      (save_outside entry foot.stack p (fun inSpill => child (mul_in_child c p (frameAddress ▸ inSpill))))

set_option maxRecDepth 16000 in
theorem addition_stage {base : Addr} {c : Invocation base} {i : Site} {s entry : CPU}
    (kind : (site i).routine = .addition) (enter : Entered c i s entry) (ctx : Context c entry)
    (left : (readLimbs entry.mem (entry.reg 10#5)).value < modulus)
    (right : (readLimbs entry.mem (entry.reg 11#5)).value < modulus) :
    let out := runDecoded BlsFpAdd.RISCV64.Standard.fullCode entry
    Native c entry (observations BlsFpAdd.RISCV64.Standard.fullCode entry) out ∧ Context c out ∧
      ScalarResult c i entry out
        (((readLimbs entry.mem (entry.reg 10#5)).value + (readLimbs entry.mem (entry.reg 11#5)).value) % modulus) := by
  have operands := scalar_at enter (.inr kind)
  have pc : entry.pc = additionAt base := by
    rw [enter.target, kind]; rfl
  obtain ⟨path, context, mem, returned, stack⟩ :=
    addition_step c pc ctx (addition_grants operands ctx pc) left right
  let out := runDecoded BlsFpAdd.RISCV64.Standard.fullCode entry
  let answer := BlsFpAdd.addResidues (readLimbs entry.mem (entry.reg 10#5)) (readLimbs entry.mem (entry.reg 11#5))
  have valid : (fieldRegion (entry.reg 12)).Valid := by
    unfold fieldRegion
    rw [operands.dst]
    exact (slot_window c _).extent
  have store : FieldWrite entry.mem (BlsFpNeg.ARM64.writeWords entry.mem (entry.reg 12) answer) (entry.reg 12) answer :=
    FieldWrite.of_store entry.mem (entry.reg 12) answer valid
  have written : FieldWrite entry.mem out.mem (entry.reg 12) answer := by
    rw [show out.mem = _ from mem]
    exact store
  have kept : Kept entry out := keeping_run (by decide +kernel)
  rw [enter.link] at returned
  have back := returned.trans (Crypto.Poly1305.RISCV64.align_link _ (resume_aligned c i))
  refine ⟨path, context, ?_, back, finish_pointers enter.pointers stack kept, kept, ?_⟩
  · have limbs : (readLimbs out.mem (entry.reg 12)).value = answer.value := congrArg Words.value written.result
    rw [operands.dst] at limbs
    apply limbs.trans
    change (BlsFpAdd.addResidues _ _).value = _
    rw [BlsFpAdd.residues_reference _ _ left right, BlsFpAdd.reference,
      BlsFpNeg.ofLE_words, BlsFpNeg.ofLE_words]
  · intro p _ dst
    apply written.outside p
    unfold fieldRegion
    rw [operands.dst]
    exact dst

end Crypto.BlsFp2Sqrt.RISCV64
