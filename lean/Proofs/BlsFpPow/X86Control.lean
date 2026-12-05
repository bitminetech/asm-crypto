import Proofs.BlsFpPow.X86Nibble
import Proofs.Poly1305.X86AeadGates

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (subtractSmall)
open Crypto.X86_64.FieldReplay (decodeAt)

inductive LatchSite where
  | scan | first | round

def LatchSite.offset : LatchSite → Nat
  | .scan => 251
  | .first => 420
  | .round => 543

def LatchSite.displacement : LatchSite → Val
  | .scan => -33#64
  | .first => 123#64
  | .round => -123#64

def LatchSite.condition : LatchSite → Cc
  | .first => .s
  | _ => .ns

def LatchSite.taken (site : LatchSite) (index : Nat) : Bool :=
  match site with
  | .first => index == 0
  | _ => 0 < index

def LatchSite.branch (site : LatchSite) : Instr := ⟨.jcc site.condition site.displacement, 2⟩

def LatchSite.code (site : LatchSite) : List Instr := [subtractSmall .r12 1#64, site.branch]

theorem LatchSite.fetched (site : LatchSite) :
    [site.offset, site.offset + 4].map (decodeAt decodeChunk x86Instructions) = site.code.map some := by
  cases site <;> decide +kernel

private theorem latch_decision (site : LatchSite) (index : Fin 96) (old : Flags) :
    site.condition.eval (Flags.sub .q (BitVec.ofNat 64 index.val) 1#64 old) = site.taken index.val := by
  have checked : ∀ i : Fin 96,
      Value.msb .q (Flags.subResult .q (BitVec.ofNat 64 i.val) 1#64) = (i.val == 0) := by decide +kernel
  have flag : (Flags.sub .q (BitVec.ofNat 64 index.val) 1#64 old).sf = (index.val == 0) := checked index
  cases site
  · change (!(Flags.sub .q (BitVec.ofNat 64 index.val) 1#64 old).sf) = decide (0 < index.val)
    rw [flag]
    by_cases zero : index.val = 0 <;> simp [zero, Nat.pos_iff_ne_zero]
  · exact flag
  · change (!(Flags.sub .q (BitVec.ofNat 64 index.val) 1#64 old).sf) = decide (0 < index.val)
    rw [flag]
    by_cases zero : index.val = 0 <;> simp [zero, Nat.pos_iff_ne_zero]

structure Latched (s t : Cpu) (site : LatchSite) (index : Nat) : Prop where
  pc : t.rip = s.rip + 6#64 + (if site.taken index then site.displacement else 0#64)
  count : t.regs.get .r12 = s.regs.get .r12 - 1#64
  other : ∀ r : GPR, r ≠ .r12 → t.regs.get r = s.regs.get r
  memory : t.mem = s.mem
  live : t.ms = none

set_option maxRecDepth 16000 in
theorem latch_effect (site : LatchSite) (s : Cpu) (i : Fin 96) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip + 6#64 + site.displacement) = true) :
    Latched s (execute site.code s) site i.val := by
  let ready := step (subtractSmall .r12 1#64) s
  have staged : ready = { s with
      regs := s.regs.set .r12 (s.regs.get .r12 - 1#64)
      flags := Flags.sub .q (s.regs.get .r12) 1#64 s.flags
      rip := s.rip + 4#64 } := by
    unfold ready subtractSmall
    rw [step_sub_reg_imm _ _ _ live]
    simp [Flags.subResult, Value.trunc_q, Value.writeView_q, Cpu.getReg]
  have decision : site.condition.eval ready.flags = site.taken i.val := by
    rw [staged, counter]
    exact latch_decision site i s.flags
  have readyLive : ready.ms = none := (congrArg Cpu.ms staged).trans live
  have pc : ready.rip = s.rip + 4#64 := congrArg Cpu.rip staged
  have regs : ready.regs = s.regs.set .r12 (s.regs.get .r12 - 1#64) := congrArg Cpu.regs staged
  have memory : ready.mem = s.mem := by rw [staged]
  change Latched s (step (site.branch) ready) site i.val
  rw [LatchSite.branch, step_jcc _ _ readyLive (by intro _; simpa [pc, BitVec.add_assoc] using target), decision]
  cases taken : site.taken i.val <;> constructor <;>
    simp [taken, pc, regs, memory, readyLive, Regs.get_set_same, BitVec.add_assoc]
  all_goals
    intro r different
    exact Regs.get_set_ne _ _ _ _ (fun same => different same.symm)

end Crypto.BlsFpPow.X86_64
