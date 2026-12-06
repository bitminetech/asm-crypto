import Proofs.BlsG1AddAffine.X86Resources
import Proofs.BlsFpAdd.X86Path
import Proofs.BlsFpAdd.X86Serial
import Proofs.BlsFpSub.X86Path
import Proofs.BlsFpSub.X86Serial

namespace Crypto.BlsG1AddAffine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute return_effect returnInstr)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)

private theorem body_saved (ops : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ ops, i ∈ Crypto.BlsFpSub.X86_64.body) (r : GPR) (kept : r ∉ Crypto.BlsFpSub.X86_64.clobbers) :
    (execute ops s).regs.get r = s.regs.get r := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := Crypto.BlsFpSub.X86_64.body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans
      (unchanged r (Crypto.BlsFpSub.X86_64.keeps_unclobbered i (within _ (by simp)) r kept))

theorem words_view (s : Cpu) (p : Val) :
    Crypto.BlsFpNeg.X86_64.memoryWords s p = readWords (byteView s.mem) p := by
  simp only [Crypto.BlsFpNeg.X86_64.memoryWords, readWords, byteView_read64]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 13000 in
private theorem subtract_leaf (s : Cpu) (live : s.ms = none)
    (table : Crypto.BlsFpNeg.X86_64.memoryWords s (Crypto.BlsFpSub.X86_64.modulusAddress s.rip) = modulusWords)
    (apart : Crypto.BlsFpSub.X86_64.PoolOutside s)
    (linkOutside : ∀ j : Fin 8, 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat)
    (returnOK : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := execute Crypto.BlsFpSub.X86_64.program s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rdi)
      (Crypto.BlsFpSub.subtractResidues (readWords (byteView s.mem) (s.regs.get .rsi)) (readWords (byteView s.mem) (s.regs.get .rdx))) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 := by
  let before := execute Crypto.BlsFpSub.X86_64.body s
  obtain ⟨written, running⟩ := Crypto.BlsFpSub.X86_64.body_serial s live table apart
  have sp : before.regs.get .rsp = s.regs.get .rsp :=
    body_saved Crypto.BlsFpSub.X86_64.body s live (fun _ h => h) _ (by decide)
  have link : before.mem.readSize .q (before.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [sp, byteView_read64, byteView_read64, written, Crypto.BlsFpNeg.X86_64.writeWords]
    exact Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun j =>
      Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (linkOutside j))
  have ready : before.stopped = false := by simp [Cpu.stopped, show before.ms = none from running]
  change byteView (step returnInstr before).mem = _ ∧ (step returnInstr before).ms = none ∧
    (step returnInstr before).rip = _ ∧ (step returnInstr before).regs.get .rsp = _
  rw [return_effect before ready (by rw [link]; exact returnOK)]
  exact ⟨by simpa only [words_view] using written, running, link, by rw [Regs.get_set_same, sp]⟩


set_option maxRecDepth 13000 in
theorem execute_add {base : Val} {curr : Cpu} {authority : Authority}
    (placed : loaded Crypto.BlsFpAdd.x86Instructions (Image.add.address base) curr)
    (pc : curr.rip = Image.add.address base)
    (live : curr.ms = none) (boundary : Crypto.BlsFpAdd.X86_64.Boundary curr)
    (grants : Crypto.BlsFpAdd.X86_64.Grants (Image.add.address base) authority 0 curr)
    (wx : ∀ p, authority.executable p → ¬ authority.writable p) :
    let out := execute Crypto.BlsFpAdd.X86_64.code curr
    let a := Crypto.BlsFpNeg.X86_64.memoryWords curr (curr.regs.get .rsi)
    let b := Crypto.BlsFpNeg.X86_64.memoryWords curr (curr.regs.get .rdx)
    ∃ events, LinkedReplay (family base) authority curr events out ∧
      Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.x86Instructions (Image.add.address base) authority curr Crypto.BlsFpAdd.X86_64.code events out ∧
      byteView out.mem = writeWords (writeWords (byteView curr.mem) (curr.regs.get .rdi)
          (Crypto.BlsFpSub.addLimbs a b).1) (curr.regs.get .rdi) (Crypto.BlsFpAdd.addResidues a b) ∧
      out.ms = none ∧ out.rip = curr.mem.readSize .q (curr.regs.get .rsp) ∧
      out.regs.get .rsp = curr.regs.get .rsp + 8#64 := by
  obtain ⟨events, run⟩ := Crypto.BlsFpAdd.X86_64.path pc placed live grants wx
  have same : Image.add.address base = BlsG1Double.X86_64.Image.add.address (Image.double.address base) :=
    child_address base .add
  exact ⟨events, lift_double (BlsG1Double.X86_64.lift_add (base := Image.double.address base) (same ▸ run)), run, Crypto.BlsFpAdd.X86_64.serial curr live boundary⟩

theorem execute_subtract {base : Val} {curr : Cpu} {authority : Authority}
    (placed : loaded Crypto.BlsFpSub.x86Instructions (Image.sub.address base) curr)
    (pc : curr.rip = Image.sub.address base)
    (live : curr.ms = none)
    (table : Crypto.BlsFpNeg.X86_64.memoryWords curr
      (Crypto.BlsFpSub.X86_64.modulusAddress curr.rip) = modulusWords)
    (apart : Crypto.BlsFpSub.X86_64.PoolOutside curr)
    (linkOutside : ∀ j : Fin 8, 48 ≤ (curr.regs.get .rsp + BitVec.ofNat 64 j.val - curr.regs.get .rdi).toNat)
    (returnOK : canonical (curr.mem.readSize .q (curr.regs.get .rsp)) = true)
    (grants : Crypto.BlsFpSub.X86_64.Grants (Image.sub.address base) authority 0 curr)
    (wx : ∀ p, authority.executable p → ¬ authority.writable p) :
    let out := execute Crypto.BlsFpSub.X86_64.program curr
    let a := readWords (byteView curr.mem) (curr.regs.get .rsi)
    let b := readWords (byteView curr.mem) (curr.regs.get .rdx)
    ∃ events, LinkedReplay (family base) authority curr events out ∧
      Crypto.X86_64.FieldReplay.Replay Image.sub.decoder Crypto.BlsFpSub.x86Instructions (Image.sub.address base) authority curr Crypto.BlsFpSub.X86_64.program events out ∧
      byteView out.mem = writeWords (byteView curr.mem) (curr.regs.get .rdi) (Crypto.BlsFpSub.subtractResidues a b) ∧
      out.ms = none ∧ out.rip = curr.mem.readSize .q (curr.regs.get .rsp) ∧
      out.regs.get .rsp = curr.regs.get .rsp + 8#64 := by
  obtain ⟨events, run⟩ := Crypto.BlsFpSub.X86_64.path pc placed live grants wx
  have same : Image.sub.address base = BlsG1Double.X86_64.Image.sub.address (Image.double.address base) :=
    child_address base .sub
  exact ⟨events, lift_double (BlsG1Double.X86_64.lift_sub (base := Image.double.address base) (same ▸ run)), run, subtract_leaf curr live table apart linkOutside returnOK⟩

end Crypto.BlsG1AddAffine.X86_64
