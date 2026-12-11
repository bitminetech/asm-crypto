import Proofs.X25519.X86FieldImage
import Proofs.X25519Invert.ARM64EntryValue
import Proofs.Ed25519Add.X86Equal
import Proofs.Ed25519Sub.X86Equal
import Proofs.X25519.X86ScaleFrame

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.X25519.Add (Words FieldElement)
open Crypto.X25519.Add.ARM64 (storeWords)
open Crypto.X25519.Invert.ARM64 (storeWords_eq)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

private theorem body_frame (body ops : List Instr) (s : Cpu) (live : s.ms = none)
    (into : ∀ i ∈ ops, i ∈ body) (r : GPR)
    (context : ∀ i ∈ body, ∀ s : Cpu, s.ms = none → (step i s).ms = none ∧
      (step i s).regs.get r = s.regs.get r) :
    (execute ops s).regs.get r = s.regs.get r := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨awake, stayed⟩ := context i (into i List.mem_cons_self) s live
    exact (ih _ awake (fun i hit => into _ (List.mem_cons_of_mem _ hit))).trans stayed

structure StoresAndReturns (dst : GPR) (s out : Cpu) (answer : Words) : Prop where
  memory : byteView out.mem = storeWords (byteView s.mem) (s.regs.get dst) answer
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  returned : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : out.ms = none
  saved : ∀ r ∈ [.rbp, .rbx, .r12, .r13, .r14, .r15], out.regs.get r = s.regs.get r

private theorem finishes (dst : GPR) (s t : Cpu) (w : Words)
    (memory : byteView t.mem = storeWords (byteView s.mem) (s.regs.get dst) w)
    (stack : t.regs.get .rsp = s.regs.get .rsp) (live : t.ms = none)
    (saved : ∀ r ∈ [.rbp, .rbx, .r12, .r13, .r14, .r15], t.regs.get r = s.regs.get r)
    (disjoint : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get dst).toNat)
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    StoresAndReturns dst s (step returnInstr t) w := by
  have retWord : t.mem.readSize .q (t.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, byteView_read64, byteView_read64, memory, storeWords_eq]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (disjoint j))
  rw [return_effect t (by simpa [Cpu.stopped] using live) (by rwa [retWord])]
  refine ⟨memory, ?_, retWord, live, ?_⟩
  · rw [Regs.get_set_same, stack]
  · intro r hr
    have away : r ≠ .rsp := by intro eq; subst r; simp at hr
    exact (Regs.get_set_ne _ _ _ _ (Ne.symm away)).trans (saved r hr)

private theorem saved_leaf (r : GPR) (member : r ∈ [.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15]) :
    r ∉ Crypto.Ed25519.Add.X86_64.clobbers ∧ r ∉ Crypto.Ed25519.Sub.X86_64.clobbers ∧
    r ∉ Crypto.X25519.MulA24.X86_64.clobbers := by
  cases r <;> simp_all

set_option maxRecDepth 8192 in
theorem add_returns (s : Cpu) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (separate : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdx).toNat) :
    StoresAndReturns .rdx s (execute Crypto.Ed25519.Add.X86_64.program s) (Crypto.Ed25519.Add.X86_64.answer s) ∧
      Crypto.X25519.Add.RepresentsSum (Crypto.Ed25519.Add.X86_64.inputA s).bytes
        (Crypto.Ed25519.Add.X86_64.inputB s).bytes (Crypto.Ed25519.Add.X86_64.answer s).bytes := by
  open Crypto.Ed25519.Add.X86_64 in
  have kept (r : GPR) (member : r ∈ [.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15]) :
      (execute body s).regs.get r = s.regs.get r :=
    body_frame body body s live (fun _ h => h) r (fun i hit st awake => by
      obtain ⟨state, frame⟩ := body_context i hit st awake
      exact ⟨state, frame r (saved_leaf r member).1⟩)
  obtain ⟨memory, awake, _, sum⟩ := Crypto.Ed25519.Add.X86_64.body_serial s live
  rw [Crypto.Ed25519.Add.X86_64.program_end]
  exact ⟨finishes .rdx s _ _ memory (kept _ (by simp)) awake
    (fun r hit => kept r (List.mem_cons_of_mem _ hit)) separate link, sum⟩

set_option maxRecDepth 8192 in
theorem sub_returns (s : Cpu) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (separate : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdx).toNat) :
    StoresAndReturns .rdx s (execute Crypto.Ed25519.Sub.X86_64.program s) (Crypto.Ed25519.Sub.X86_64.answer s) ∧
      Crypto.Reference.Curve25519Sub.RepresentsDifference (Crypto.Ed25519.Sub.X86_64.inputA s).bytes
        (Crypto.Ed25519.Sub.X86_64.inputB s).bytes (Crypto.Ed25519.Sub.X86_64.answer s).bytes := by
  open Crypto.Ed25519.Sub.X86_64 in
  have kept (r : GPR) (member : r ∈ [.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15]) :
      (execute body s).regs.get r = s.regs.get r :=
    body_frame body body s live (fun _ h => h) r (fun i hit st awake => by
      obtain ⟨state, frame⟩ := body_context i hit st awake
      exact ⟨state, frame r (saved_leaf r member).2.1⟩)
  obtain ⟨memory, awake, _, difference⟩ := Crypto.Ed25519.Sub.X86_64.body_serial s live
  rw [Crypto.Ed25519.Sub.X86_64.program_end]
  exact ⟨finishes .rdx s _ _ memory (kept _ (by simp)) awake
    (fun r hit => kept r (List.mem_cons_of_mem _ hit)) separate link, difference⟩

set_option maxRecDepth 8192 in
theorem scale_returns (s : Cpu) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (separate : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rsi).toNat) :
    StoresAndReturns .rsi s (execute Crypto.X25519.MulA24.X86_64.program s) (Crypto.X25519.MulA24.X86_64.answer s) ∧
      Crypto.X25519.MulA24.RepresentsScale (Crypto.X25519.MulA24.X86_64.inputA s).bytes
        (Crypto.X25519.MulA24.X86_64.answer s).bytes := by
  open Crypto.X25519.MulA24.X86_64 in
  have kept (r : GPR) (member : r ∈ [.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15]) :
      (execute body s).regs.get r = s.regs.get r :=
    LadderFrame.body_frame body s live (fun _ h => h) r (saved_leaf r member).2.2
  obtain ⟨memory, awake, _, scaled⟩ := Crypto.X25519.MulA24.X86_64.body_serial s live
  rw [Crypto.X25519.MulA24.X86_64.program_end]
  exact ⟨finishes .rsi s _ _ memory (kept _ (by simp)) awake
    (fun r hit => kept r (List.mem_cons_of_mem _ hit)) separate link, scaled⟩

end Crypto.X25519.Ladder.X86_64
