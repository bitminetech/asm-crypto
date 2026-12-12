import Proofs.BlsFpPow.X86StandardProductMemory
import Proofs.BlsFpPow.X86ADXProductMemory
import Proofs.Poly1305.X86MacStart
import Proofs.KzgFrInverse.X86CopySupport
import Proofs.X25519Invert.X86BoundaryGrants

namespace Crypto.BlsFpPow.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted data_grants_append push_grants callerEnter callerStack
  enteredCaller entered_caller_state caller_enter_execution move move_effect execute_append)
open Crypto.BlsFpPow.X86_64 (localStack)

def capture : List Instr := callerEnter 824#64 7 ++ [move .rbx .rdx, move .rbp .rsi]

def captureState (s : Cpu) : Cpu :=
  execute [move .rbx .rdx, move .rbp .rsi] (enteredCaller s 824#64 7)

structure Captured (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = localStack s
  destination : t.regs.get .rbx = s.regs.get .rdx
  exponent : t.regs.get .rbp = s.regs.get .rsi
  source : t.regs.get .rdi = s.regs.get .rdi
  pc : t.rip = s.rip + 23#64
  memory : t.mem = pushedMemory s 6
  active : t.ms = none

set_option maxRecDepth 16000 in
theorem capture_effect (s : Cpu) (live : s.ms = none) :
    execute capture s = captureState s ∧ Captured s (captureState s) := by
  constructor
  · rw [capture, execute_append, caller_enter_execution _ _ _ live]
    rfl
  · let entered := enteredCaller s 824#64 7
    let dst := step (move .rbx .rdx) entered
    obtain ⟨active, pc, regs, mem⟩ := entered_caller_state s 824#64 7
    change entered.ms = s.ms at active
    change entered.regs = _ at regs
    change entered.rip = _ at pc
    change entered.mem = _ at mem
    have first := move_effect entered .rbx .rdx (active.trans live)
    have dstLive : dst.ms = none := (congrArg Cpu.ms first).trans (active.trans live)
    have second := move_effect dst .rbp .rsi dstLive
    change Captured s (step (move .rbp .rsi) dst)
    rw [second]
    constructor <;> simp (config := {decide := true}) [dst, first, regs, pc, mem, localStack,
      active, live, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]


set_option maxRecDepth 18000 in
theorem capture_checked (accelerated : Bool) : checkedFragment accelerated 0 capture = true := by
  cases accelerated <;> decide +kernel

private theorem capture_grants {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    DataGrants c.authority capture c.cpu := by
  rw [capture, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ c.active ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i hi j hj _
    have limit : i < 48 := hi
    have dst : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (frame c.cpu).base + BitVec.ofNat 64 (928 - i + j) := by
      change c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        c.cpu.regs.get .rsp - 936#64 + BitVec.ofNat 64 (928 - i + j)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [dst]
    exact c.stackWrite _ (caller_region_contains_offset _ c.frame_valid _ (by change _ < 936; omega))
  · repeat' first | exact True.intro | refine ⟨⟨[], rfl, by simp⟩, ?_⟩

theorem capture_replay_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    WrapperReplay accelerated base c.authority c.cpu (Crypto.X25519.Mul.X86_64.publicEvents capture c.cpu) (captureState c.cpu) := by
  have effects := capture_effect c.cpu c.active
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  rw [← effects.1]
  apply replay_fragment_events (capture_checked accelerated) pc c.image c.wrapperRights (capture_grants c)
  exact (congrArg Cpu.ms effects.1).trans effects.2.active

theorem capture_replay {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    ∃ events, WrapperReplay accelerated base c.authority c.cpu events (captureState c.cpu) := by
  exact ⟨_, capture_replay_exact c⟩

end Crypto.BlsFpPow.X86_64.Standard
