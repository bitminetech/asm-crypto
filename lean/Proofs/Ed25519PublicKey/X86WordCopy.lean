import Proofs.Ed25519PublicKey.X86EncodeImages
import Proofs.Ed25519PublicKey.X86FieldResults

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta)

def stackCopyRead (src : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := BitVec.ofNat 64 src}), if src = 0 then 4 else 5⟩
def stackCopyWrite (dst : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rbx, disp := BitVec.ofNat 64 dst}) (.reg .rax), if dst = 0 then 3 else 4⟩
def stackCopyWord (start i : Nat) : List Instr := [stackCopyRead (start + 8 * i), stackCopyWrite (8 * i)]
def stackCopySource (s : Cpu) (start : Nat) := s.regs.get .rsp + BitVec.ofNat 64 start
def stackCopyTarget (s : Cpu) := s.regs.get .rbx
def stackCopyValue (s : Cpu) (start i : Nat) :=
  s.mem.readSize .q (stackCopySource s start + BitVec.ofNat 64 (8 * i))

def stackCopyPrefix (s : Cpu) (start : Nat) : Nat → Cpu
  | 0 => s
  | n + 1 => run (stackCopyWord start n) (stackCopyPrefix s start n)

theorem stackCopyRead_effect (s : Cpu) (src : Nat) (live : s.ms = none) :
    step (stackCopyRead src) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 src))
      rip := s.rip + BitVec.ofNat 64 (stackCopyRead src).len} := by
  unfold stackCopyRead
  rw [step_mov_reg_mem .q _ _ live rfl]
  simp [Value.writeView_q, Ea.addr, Ea.offset]

theorem stackCopyWrite_effect (s : Cpu) (dst : Nat) (live : s.ms = none) :
    step (stackCopyWrite dst) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rbx + BitVec.ofNat 64 dst) (s.regs.get .rax)
      rip := s.rip + BitVec.ofNat 64 (stackCopyWrite dst).len} := by
  unfold stackCopyWrite
  rw [step_mov_mem_reg .q _ _ live rfl]
  simp [Ea.addr, Ea.offset, Cpu.getReg]

structure CopyWordView (s out : Cpu) (start i : Nat) : Prop where
  mem : out.mem = s.mem.writeSize .q (stackCopyTarget s + BitVec.ofNat 64 (8 * i)) (stackCopyValue s start i)
  stack : out.regs.get .rsp = s.regs.get .rsp
  output : out.regs.get .rbx = s.regs.get .rbx
  live : out.ms = none

theorem stackCopyWord_effect (s : Cpu) (start i : Nat) (live : s.ms = none) :
    CopyWordView s (run (stackCopyWord start i) s) start i := by
  let mid := step (stackCopyRead (start + 8 * i)) s
  have a := stackCopyRead_effect s (start + 8 * i) live
  have running : mid.ms = none := (congrArg Cpu.ms a).trans live
  have b := stackCopyWrite_effect mid (8 * i) running
  change CopyWordView s (step (stackCopyWrite (8 * i)) mid) start i
  rw [b, show mid = _ from a]
  constructor <;>
    simp (config := {decide := true}) [stackCopyTarget, stackCopyValue, stackCopySource,
      Regs.get_set_ne, Regs.get_set_same, live, BitVec.ofNat_add, BitVec.add_assoc]

structure CopyPrefixView (s out : Cpu) (start n : Nat) : Prop where
  mem : byteView out.mem = writeWords (byteView s.mem) (stackCopyTarget s) (stackCopyValue s start) n
  stack : out.regs.get .rsp = s.regs.get .rsp
  output : out.regs.get .rbx = s.regs.get .rbx
  live : out.ms = none

private theorem copyStillLive (s : Cpu) (start n : Nat)
    (apart : ∀ i : Fin 8,
      8 * n ≤ (stackCopySource s start + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 i.val - stackCopyTarget s).toNat) :
    (writeWords (byteView s.mem) (stackCopyTarget s) (stackCopyValue s start) n).read64
      (stackCopySource s start + BitVec.ofNat 64 (8 * n)) =
      (byteView s.mem).read64 (stackCopySource s start + BitVec.ofNat 64 (8 * n)) := by
  apply read64_eq_of_cells
  intro i
  exact writeWords_outside _ _ _ n _ (apart i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem stackCopyPrefix_effect (s : Cpu) (start total : Nat) (live : s.ms = none)
    (apart : ∀ i : Fin total, ∀ j : Fin 8,
      8 * i.val ≤ (stackCopySource s start + BitVec.ofNat 64 (8 * i.val) +
        BitVec.ofNat 64 j.val - stackCopyTarget s).toNat)
    (n : Nat) (bound : n ≤ total) :
    CopyPrefixView s (stackCopyPrefix s start n) start n := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, live⟩
  | succ n ih =>
    let mid := stackCopyPrefix s start n
    have prev := ih (by omega)
    have step := stackCopyWord_effect mid start n prev.live
    have target : stackCopyTarget mid = stackCopyTarget s := prev.output
    have source : stackCopySource mid start = stackCopySource s start := by rw [stackCopySource, prev.stack]; rfl
    have value : stackCopyValue mid start n = stackCopyValue s start n := by
      unfold stackCopyValue
      rw [source, byteView_read64, prev.mem, byteView_read64]
      exact copyStillLive s start n (apart ⟨n, by omega⟩)
    change CopyPrefixView s (run (stackCopyWord start n) mid) start (n+1)
    refine ⟨?_, step.stack.trans prev.stack, step.output.trans prev.output, step.live⟩
    rw [step.mem, byteView_write64, prev.mem, target, value]
    rfl

theorem stackCopyPrefix_code (s : Cpu) (start n : Nat) :
    stackCopyPrefix s start n = run ((List.range n).flatMap (stackCopyWord start)) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stackCopyPrefix, ih, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [run, List.foldl_append]

theorem pointCopy_code (s : Cpu) : run mulOutputCode s = stackCopyPrefix s 0 16 := by
  rw [stackCopyPrefix_code]
  rfl

theorem powerCopy_code (s : Cpu) : run powerOutputCode s = stackCopyPrefix s 32 4 := by
  rw [stackCopyPrefix_code]
  rfl

end Crypto.Ed25519.PublicKey.X86_64
