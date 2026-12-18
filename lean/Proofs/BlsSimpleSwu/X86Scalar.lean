import Proofs.BlsSimpleSwu.X86ScalarRoom
import Proofs.BlsFp2Mul.ScalarMemory
import Proofs.BlsFp2Add.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpAdd (addResidues residues_reference)
open Crypto.BlsFpAdd.X86_64 (Boundary body clobbers program program_end serial body_context keeps_unclobbered path public_trace)
open Crypto.BlsFp2Mul (fieldRegion coefficient_write_outside read_field_written)
open Crypto.BlsFp2Add.ARM64 (high_outside original_words)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)
open Crypto.ChaCha20.X86_64 (returnInstr)
open Crypto.BlsG2Uncompress.X86_64 (CallFrame)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

private theorem store_pair (m : Arm64.Memory) (p : Val) (w : Words)
    (valid : (fp2Region p).Valid) :
    (readFp2 (writeWords m p w) p).values = (w.value,(readFp2 m p).values.2) := by
  have unchanged := original_words m p (p + 48#64) w (high_outside p p valid valid (.inl rfl))
  simp only [readFp2, BlsFp2Add.Coefficients.values, read_field_written, unchanged]

private theorem low_field (p : Val) :
    fieldRegion p = HMACSHA256.regionSlice (fp2Region p) 0 48 := by
  simp [fieldRegion, HMACSHA256.regionSlice, fp2Region]

def scalarResult (origin current : Cpu) :=
  increment (value origin current (.work 7))

private theorem body_frame (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))

private theorem return_preserves (s : Cpu) (r : GPR) (away : r ≠ .rsp) :
    (step returnInstr s).regs.get r = s.regs.get r := by
  change (step ⟨.ret, 1⟩ s).regs.get r = _
  cases stopped : s.stopped <;>
    cases target : canonical (s.readMem .q (s.regs.get .rsp)) <;> cases machineError : s.ms <;>
    simp [step, stopped, Op.lockIllegal, target, machineError, Cpu.halt, Cpu.setReg, Value.writeView,
      Regs.get_set_ne, away.symm]


theorem scalar_frame (live : s.ms = none) (boundary : Boundary s) :
    CallFrame s (execute program s) := by
  obtain ⟨_, alive, pc, sp⟩ := serial s live boundary
  refine ⟨pc,sp,alive,?_⟩
  intro i
  rw [program_end]
  exact (return_preserves _ _ (by revert i; decide +kernel)).trans
    (body_frame body s live (fun _ h => h) _ (by revert i; decide +kernel))

theorem scalar_done (g : Geometry a) (p : ScalarReady base a s)
    (h : Invoke fast base .plusOne ra a s ev t)
    (q : ScalarInput (CallSite.plusOne.target fast base) ra t) :
    Wrote base a s (execute program t) .plusOne 7 (scalarResult a s) := by
  let dst := (Operand.work 7).addr (layout a)
  have valid : (fp2Region dst).Valid := Operand.valid g.layout_valid (.work 7)
  let x := memoryWords t (t.regs.get .rsi)
  let y := memoryWords t (t.regs.get .rdx)
  have left : x = readWords (byteView t.mem) dst := by
    unfold x
    rw [h.child.scalar_src]
    exact BlsG2Uncompress.X86_64.native_limbs _ _
  have val : (addResidues x y).value =
      ((readFp2 (byteView s.mem) dst).values.1 + fromFp Fp.one) % BlsFpNeg.modulus := by
    have sum := residues_reference x y q.boundary.left q.boundary.right
    simp only [BlsFpAdd.reference, ofLE_words] at sum
    have src : x.value = (readFp2 (byteView s.mem) dst).values.1 := by
      rw [left, ← h.child.read g (.work 7)]
      rfl
    rw [sum, src, show y.value = _ from q.one]
  have written : byteView (execute program t).mem =
      writeWords (writeWords (byteView t.mem) dst (BlsFpSub.addLimbs x y).1) dst (addResidues x y) := by
    have stored := (serial t h.child.step.live q.boundary).1
    rw [h.child.scalar_dst] at stored
    exact stored
  refine p.toLocalState.write g h.child (scalar_frame h.child.step.live q.boundary) ?_ ?_
  · change (readFp2 (byteView (execute program t).mem) dst).values = _
    rw [written,store_pair _ _ _ valid,store_pair _ _ _ valid,val,h.child.read g (.work 7)]
    rfl
  · intro addr _ away
    have outside : ¬(fieldRegion dst).Contains addr := by
      rw [low_field]
      exact fun hit => away (regionSlice_inside _ 0 48 valid (by change 48 ≤ 96; decide) addr hit)
    have good : (fieldRegion dst).Valid := by
      rw [low_field]
      exact regionSlice_valid _ 0 48 valid (by change 48 ≤ 96; decide)
    refine Crypto.ARM64.Imported.read8_of_cell (m := byteView (execute program t).mem)
      (before := byteView t.mem) addr ?_
    rw [written]
    exact (coefficient_write_outside _ _ _ good _ outside).trans
      (coefficient_write_outside _ _ _ good _ outside)

theorem paired_scalar (ga : Gate fast base ra a) (gb : Gate fast base rb b) (same : SamePublic a b)
    (left : ScalarRoom (CallSite.plusOne.target fast base) ra (slots fast base .plusOne a))
    (right : ScalarRoom (CallSite.plusOne.target fast base) rb (slots fast base .plusOne b))
    (ha : ScalarReady base a s) (hb : ScalarReady base b t) :
    ∃ events outA outB, events.length ≤ 4 + program.length ∧
      Path fast base ra s events outA ∧ Path fast base rb t events outB ∧
      Wrote base a s outA .plusOne 7 (scalarResult a s) ∧
      Wrote base b t outB .plusOne 7 (scalarResult b t) := by
  obtain ⟨front,u,v,len,h,k⟩ := paired_invoke ha.toLocalState hb.toLocalState ga gb same
  have x := h.scalar_input left ga.geometry ha
  have y := k.scalar_input right gb.geometry hb
  obtain ⟨e,l⟩ := path h.child.step.pc x.image h.child.step.live x.grants ga.code.separate
  obtain ⟨f,r⟩ := path k.child.step.pc y.image k.child.step.live y.grants gb.code.separate
  have eq := public_trace l r (h.child.scalar_public k.child same) h.child.step.pc
  subst f
  refine ⟨_,_,_,?_,(Path.wrapper h.path).append (.linked .scalar (scalar_linked l)),
    (Path.wrapper k.path).append (.linked .scalar (scalar_linked r)),
    scalar_done ga.geometry ha h x,scalar_done gb.geometry hb k y⟩
  rw [List.length_append,l.event_count]
  exact Nat.add_le_add_right len _

#print axioms scalar_frame
#print axioms scalar_done
#print axioms paired_scalar

end Crypto.BlsSimpleSwu.X86_64
