import Proofs.BlsFp2Sqrt.X86Select

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (move move_effect)

def rootWord (i : Nat) : List Instr :=
  [load .rax .rsp (BitVec.ofNat 64 (96 + 8*i)) (if i < 4 then 5 else 8),
    load .rdx .rsp (BitVec.ofNat 64 (144 + 8*i)) 8, move .rsi .rax, cmove .rax .rdx, cmove .rdx .rsi,
    store .rbx .rax (BitVec.ofNat 64 (8*i)) (if i = 0 then 3 else 4),
    store .rbx .rdx (BitVec.ofNat 64 (48+8*i)) 4]

def rootPacket : List Instr := (List.range 6).flatMap rootWord

set_option maxRecDepth 26000 in
set_option maxHeartbeats 9000000 in
theorem root_image : CodePacket 491 rootPacket := checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)

def lowValue (s : Cpu) (i : Nat) := s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (96+8*i))
def highValue (s : Cpu) (i : Nat) := s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (144+8*i))

structure RootWritten (s t : Cpu) (i : Nat) : Prop where
  mem : t.mem = (s.mem.writeSize .q (s.regs.get .rbx + BitVec.ofNat 64 (8*i))
    (if s.flags.zf then highValue s i else lowValue s i)).writeSize .q
    (s.regs.get .rbx + BitVec.ofNat 64 (48+8*i)) (if s.flags.zf then lowValue s i else highValue s i)
  pc : t.rip = s.rip + BitVec.ofNat 64 (((rootWord i).map Instr.len).sum)
  flags : t.flags = s.flags
  active : t.ms = none
  other : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → t.regs.get r = s.regs.get r

set_option maxRecDepth 18000 in
theorem write_root (s : Cpu) (i : Nat) (live : s.ms = none) : RootWritten s (execute (rootWord i) s) i := by
  simp only [rootWord, execute, List.foldl_cons, List.foldl_nil]
  rw [read_step _ .rax _ _ _ live, read_step _ .rdx _ _ _ (by exact live), move_effect _ _ _ (by exact live),
    cmove_step _ .rax .rdx (by exact live), cmove_step _ .rdx .rsi (by exact live),
    write_step _ .rbx .rax _ _ (by exact live), write_step _ .rbx .rdx _ _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [lowValue, highValue, rootWord, move, load, store, cmove,
    Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc, BitVec.ofNat_add]
  · simp only [← BitVec.add_assoc]
    rfl
  · intro r a b c
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm a), Regs.get_set_ne _ _ _ _ (Ne.symm b),
      Regs.get_set_ne _ _ _ _ (Ne.symm c)]

end Crypto.BlsFp2Sqrt.X86_64
