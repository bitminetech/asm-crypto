import Proofs.Ed25519FePow.X86FreshEntry

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted data_grants_append execute_append loaded)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

private def outputWord (i : Nat) :=
  transferWordFrom .rsp (BitVec.ofNat 64 (32 + 8*i)) (BitVec.ofNat 64 (8*i)) .rbx 5 (if i = 0 then 3 else 4)

private def outputCode (n : Nat) := (List.range n).flatMap outputWord

def emitted (s : Cpu) := execute powerOutputCode s

def resultWord (s : Cpu) (i : Nat) :=
  s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (32+8*i))

structure Stored {base : Val} (c : Call base) (s t : Cpu) (n : Nat) : Prop where
  grants : DataGrants c.auth (outputCode n) s
  pc : t.rip = s.rip + BitVec.ofNat 64 (if n = 0 then 0 else 9*n-1)
  live : t.ms = none
  registers : ∀ r : GPR, r ≠ .rax → t.regs.get r = s.regs.get r
  memory : t.mem = writes s.mem (s.regs.get .rbx) (resultWord s) n

private theorem outside_output {base : Val} (c : Call base) (p : Val) (n : Nat) (fit : n ≤ 4)
    (away : ¬(outputArea c.cpu).Contains p) :
    8*n ≤ (p - (outputArea c.cpu).base).toNat := by
  let r := regionSlice (outputArea c.cpu) 0 (8*n)
  have size : 0 + 8*n ≤ (outputArea c.cpu).bytes := by change 0 + 8*n ≤ 32; omega
  have valid := regionSlice_valid (outputArea c.cpu) 0 (8*n) c.outputValid size
  have sep := caller_outside_delta r valid p (fun h => away (regionSlice_inside _ _ _ c.outputValid size p h))
  simpa [r, regionSlice, BitVec.add_zero] using sep

private theorem output_effect {base : Val} (c : Call base) (s : Cpu) (n : Nat) (bound : n ≤ 4)
    (stack : s.regs.get .rsp = localStack c.cpu) (dest : s.regs.get .rbx = (outputArea c.cpu).base)
    (live : s.ms = none) :
    Stored c s (execute (outputCode n) s) n := by
  induction n with
  | zero => exact ⟨trivial, (BitVec.add_zero _).symm, live, fun _ _ => rfl, rfl⟩
  | succ n ih =>
    let p := execute (outputCode n) s
    have h := ih (by omega)
    have next : outputCode (n + 1) = outputCode n ++ outputWord n := by simp [outputCode, List.range_succ]
    have endStep : execute (outputCode (n + 1)) s = execute (outputWord n) p := by rw [next, execute_append]
    have sp : p.regs.get .rsp = s.regs.get .rsp := h.registers .rsp (by decide)
    have dst : p.regs.get .rbx = s.regs.get .rbx := h.registers .rbx (by decide)
    have word : resultWord p n = resultWord s n := by
      unfold resultWord
      rw [sp]
      apply Mem.readN_congr _ _ _ 8
      intro j jfit
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.memory]
      apply writes_outside
      rw [dest]
      refine outside_output c _ n (by omega) (fun away => c.stackOutput _ ⟨?_, away⟩)
      rw [stack, localStack, BitVec.add_assoc]
      change (stackArea c.cpu).Contains ((stackArea c.cpu).base +
        (BitVec.ofNat 64 80 + BitVec.ofNat 64 (32 + 8*n + j)))
      rw [← BitVec.ofNat_add]
      exact c.stackByte _ (by omega)
    have load : DataPermitted c.auth ⟨false, p.regs.get .rsp + BitVec.ofNat 64 (32+8*n), 8⟩ := by
      rw [sp, stack, localStack, BitVec.add_assoc]
      change DataPermitted c.auth ⟨false, (stackArea c.cpu).base +
        (BitVec.ofNat 64 80 + BitVec.ofNat 64 (32+8*n)), 8⟩
      rw [← BitVec.ofNat_add]
      exact c.stackData false _ 8 (by omega)
    have store : DataPermitted c.auth ⟨true, p.regs.get .rbx + BitVec.ofNat 64 (8*n), 8⟩ := by
      intro addr hit
      obtain ⟨j, fits, rfl⟩ := hit
      change j < 8 at fits
      rw [dst, dest, BitVec.add_assoc, ← BitVec.ofNat_add]
      have there := caller_region_contains_offset _ c.outputValid (8*n+j)
        (by change 8*n+j < 32; omega)
      exact ⟨c.dataPC _ (.inr (.inr there)), c.outputWrite _ there⟩
    have grants : DataGrants c.auth (outputCode (n + 1)) s := by
      rw [next, data_grants_append]
      exact ⟨h.grants, transfer_from_grants _ _ _ _ _ _ _ (by decide) h.live load store⟩
    have stepEq := transferWordFrom_effect p .rsp (BitVec.ofNat 64 (32+8*n)) (BitVec.ofNat 64 (8*n)) .rbx 5
      (if n = 0 then 3 else 4) (by decide) h.live
    change execute (outputWord n) p = _ at stepEq
    rw [endStep, stepEq]
    refine ⟨grants, ?_, h.live, ?_, ?_⟩
    · rw [h.pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      by_cases z : n = 0 <;> simp [z] <;> congr 1 <;> omega
    · intro r untouched
      rw [Regs.get_set_ne _ _ _ _ (Ne.symm untouched)]
      exact h.registers r untouched
    · change p.mem.writeSize .q (p.regs.get .rbx + BitVec.ofNat 64 (8*n)) (resultWord p n) = _
      rw [h.memory, dst, word, writes]
      simp [Nat.mul_comm]

theorem emit_observed {base : Val} (c : Call base) (s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = localStack c.cpu) (dest : s.regs.get .rbx = (outputArea c.cpu).base)
    (pc : s.rip = base + 204#64) (text : loaded instructions base s) :
    LinkedReplay base c.auth s (Crypto.X25519.Mul.X86_64.publicEvents powerOutputCode s) (emitted s) ∧
      Stored c s (emitted s) 4 := by
  have out := output_effect c s 4 (by decide) stack dest live
  exact ⟨fragment_observed (off := 204) (ops := powerOutputCode) (by decide +kernel)
    pc text c.wrapperCode out.grants out.live, out⟩

theorem emit {base : Val} (c : Call base) (s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = localStack c.cpu) (dest : s.regs.get .rbx = (outputArea c.cpu).base)
    (pc : s.rip = base + 204#64) (text : loaded instructions base s) :
    Path base c.auth s (emitted s) ∧ Stored c s (emitted s) 4 :=
  let h := emit_observed c s live stack dest pc text
  ⟨⟨_, h.1⟩, h.2⟩

theorem stored_value {base : Val} {c : Call base} {s t : Cpu} (h : Stored c s t 4) :
    fieldAt t (s.regs.get .rbx) = accumulator s := by
  have each (i : Fin 4) :
      t.mem.readSize .q (s.regs.get .rbx + BitVec.ofNat 64 (8*i.val)) = resultWord s i.val := by
    rw [byteView_read64, h.memory, writes_byteView]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  unfold fieldAt accumulator fieldAt
  have same : memoryWords t (s.regs.get .rbx) = memoryWords s (s.regs.get .rsp + 32#64) := by
    unfold memoryWords
    have low := each 0
    rw [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] at low
    have one : t.mem.readSize .q (s.regs.get .rbx + (8 : Val)) = resultWord s 1 := each 1
    have two : t.mem.readSize .q (s.regs.get .rbx + (16 : Val)) = resultWord s 2 := each 2
    have three : t.mem.readSize .q (s.regs.get .rbx + (24 : Val)) = resultWord s 3 := each 3
    rw [low, one, two, three]
    simp only [resultWord, BitVec.add_assoc]
    rfl
  rw [same]

end Crypto.Ed25519.FePow.X86_64
