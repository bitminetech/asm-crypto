import Proofs.Ed25519PublicKey.X86FreezeResult
import Proofs.Ed25519PublicKey.X86CallerFieldAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.X25519.Add.X86_64 (memoryWords storeWords)
open Crypto.X25519.Mul.X86_64 (nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

structure FreezeCallerMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : Crypto.Ed25519.Freeze.X86_64.loaded freezeImage base s
  code : CodeAuthority freezeImage base auth
  pc : s.rip = base
  live : s.ms = none
  input : FieldReadBytes auth (s.regs.get .rsi) 32
  output : FieldWriteBytes auth (s.regs.get .rdi) 32
  link : FieldReadBytes auth (s.regs.get .rsp) 8
  transfer : FieldReturn s

theorem callerFreeze_placement {base auth s} (entry : FreezeCallerMemory base auth s) :
    FreezePlacement base auth s :=
  ⟨entry.pc, entry.text, entry.live, ⟨by rw [← fieldImages_checked.2.2.2]; exact entry.code.code,
    fun _ => entry.input, entry.output, entry.link⟩, entry.code.separate⟩

private theorem freezeKeeps (s : Cpu) (code : List Instr) (live : s.ms = none) (r : GPR)
    (pass : ∀ i ∈ code, i ∈ Crypto.Ed25519.Freeze.X86_64.body)
    (safe : Crypto.Ed25519.Freeze.X86_64.body.all (fun i => Crypto.Ed25519.Freeze.X86_64.keeps i r) = true) :
    (execute code s).regs.get r = s.regs.get r := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    have known := pass i (by simp)
    have ctx := Crypto.Ed25519.Freeze.X86_64.body_context i known s live
    exact (ih (step i s) ctx.1 (fun j h => pass j (List.mem_cons_of_mem _ h))).trans
      (ctx.2 r (List.all_eq_true.mp safe i known))

structure CallerFreezeResult (s out : Cpu) : Prop where
  live : out.ms = none
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  outside : ∀ p, 32 ≤ (p - s.regs.get .rdi).toNat → (byteView out.mem).cells p = (byteView s.mem).cells p
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : (memoryWords out (s.regs.get .rdi)).value = Crypto.Ed25519.PublicKey.residue (fieldAt s (s.regs.get .rsi))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem callerFreeze_result (s : Cpu) (live : s.ms = none) (transfer : FieldReturn s) :
    CallerFreezeResult s (execute Crypto.Ed25519.Freeze.X86_64.program s) := by
  let body := Crypto.Ed25519.Freeze.X86_64.body
  let pre := execute body s
  let target := s.regs.get .rdi
  let answer := Crypto.Ed25519.Freeze.reduceWords (memoryWords s (s.regs.get .rsi))
  have math := freezeResult s live transfer
  obtain ⟨memory, running, _⟩ := Crypto.Ed25519.Freeze.X86_64.body_serial s live
  have store : storeWords (byteView s.mem) target answer = writeWords (byteView s.mem) target (nthWord answer) 4 := by
    simp [storeWords, writeWords, nthWord]
  have sp : pre.regs.get .rsp = s.regs.get .rsp :=
    freezeKeeps s body live .rsp (fun _ h => h) (by decide +kernel)
  have linkWord : pre.mem.readSize .q (pre.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [sp, byteView_read64, byteView_read64, show byteView pre.mem = _ from memory, store]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (transfer.outside j))
  have back := return_effect pre (by simp [Cpu.stopped, show pre.ms = none from running]) (linkWord.symm ▸ transfer.target)
  rw [Crypto.Ed25519.Freeze.X86_64.program_end, show step returnInstr pre = _ from back]
  refine ⟨running, linkWord, ?_, ?_, ?_, ?_⟩
  · rw [Regs.get_set_same, sp]
  · intro p away
    change (byteView pre.mem).cells p = _
    rw [show byteView pre.mem = _ from memory, store]
    exact writeWords_outside _ _ _ 4 p away
  · intro i
    have notStack : ∀ i : Fin 6, GPR.rsp ≠ savedReg i := by decide +kernel
    rw [Regs.get_set_ne _ _ _ _ (notStack i)]
    have preserve : ∀ i : Fin 6, body.all (fun ins => Crypto.Ed25519.Freeze.X86_64.keeps ins (savedReg i)) = true := by
      decide +kernel
    exact freezeKeeps s body live (savedReg i) (fun _ h => h) (preserve i)
  · rw [Crypto.Ed25519.Freeze.X86_64.program_end, show step returnInstr pre = _ from back] at math
    exact math

end Crypto.Ed25519.PublicKey.X86_64
