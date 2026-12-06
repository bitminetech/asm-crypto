import Proofs.Ed25519PublicKey.X86EncodeExecution
import Proofs.Ed25519Freeze.X86Equal
import Proofs.Ed25519PublicKey.X86FieldResults
import Proofs.Ed25519PublicKey.PointArithmetic

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X25519.Add (Words ofLE_words)
open Crypto.X25519.Add.X86_64 (storeWords memoryWords)
open Crypto.X25519.Mul.X86_64 (nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.Ed25519.PublicKey (residue)

private theorem freezeBodyStack (s : Cpu) (code : List Instr) (live : s.ms = none)
    (program : ∀ i ∈ code, i ∈ Crypto.Ed25519.Freeze.X86_64.body) :
    (execute code s).regs.get .rsp = s.regs.get .rsp := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    have ctx := Crypto.Ed25519.Freeze.X86_64.body_context i (program _ (by simp)) s live
    have keeps : Crypto.Ed25519.Freeze.X86_64.body.all
        (fun instr => Crypto.Ed25519.Freeze.X86_64.keeps instr .rsp) = true := by decide +kernel
    exact (ih (step i s) ctx.1 (fun j h => program j (List.mem_cons_of_mem _ h))).trans
      (ctx.2 .rsp (List.all_eq_true.mp keeps i (program _ (by simp))))

private theorem frozen_words (s : Cpu) (m : Arm64.Memory) (p : Val) (w : Words)
    (stored : byteView s.mem = storeWords m p w) : memoryWords s p = w := by
  have stores : storeWords m p w = writeWords m p (nthWord w) 4 := by simp [storeWords, writeWords, nthWord]
  have word (i : Fin 4) : s.mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) = nthWord w i.val := by
    rw [byteView_read64, stored, stores]
    exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)
  have a : s.mem.readSize .q p = w.low := by simpa [nthWord] using word 0
  have b : s.mem.readSize .q (p + 8#64) = w.midLow := word 1
  have c : s.mem.readSize .q (p + 16#64) = w.midHigh := word 2
  have d : s.mem.readSize .q (p + 24#64) = w.high := word 3
  change ⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8#64), s.mem.readSize .q (p + 16#64),
    s.mem.readSize .q (p + 24#64)⟩ = w
  rw [a, b, c, d]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem freezeResult (s : Cpu) (live : s.ms = none) (ret : FieldReturn s) :
    (memoryWords (execute Crypto.Ed25519.Freeze.X86_64.program s) (s.regs.get .rdi)).value =
      residue (fieldAt s (s.regs.get .rsi)) := by
  let pre := execute Crypto.Ed25519.Freeze.X86_64.body s
  obtain ⟨memory, running, correct⟩ := Crypto.Ed25519.Freeze.X86_64.body_serial s live
  let answer := Crypto.Ed25519.Freeze.reduceWords (memoryWords s (s.regs.get .rsi))
  have sp : pre.regs.get .rsp = s.regs.get .rsp :=
    freezeBodyStack s Crypto.Ed25519.Freeze.X86_64.body live (fun _ h => h)
  have store : storeWords (byteView s.mem) (s.regs.get .rdi) answer =
      writeWords (byteView s.mem) (s.regs.get .rdi) (nthWord answer) 4 := by
    simp [storeWords, writeWords, nthWord]
  have target : pre.mem.readSize .q (pre.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [sp, byteView_read64, byteView_read64, show byteView pre.mem = _ from memory, store]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (ret.outside j))
  have returnStep := return_effect pre (by simp [Cpu.stopped, show pre.ms = none from running]) (target.symm ▸ ret.target)
  rw [Crypto.Ed25519.Freeze.X86_64.program_end, show step returnInstr pre = _ from returnStep]
  change (memoryWords pre (s.regs.get .rdi)).value = _
  rw [frozen_words _ _ _ answer memory, ← ofLE_words]
  exact correct

end Crypto.Ed25519.PublicKey.X86_64
