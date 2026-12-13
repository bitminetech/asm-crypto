import Proofs.Ed25519Verify.X86RootGates

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText observedDataGrants)
open Crypto.Ed25519.Sign.X86_64 (seed_events)
open Native (Replay)

def zeroFlag : Instr := ⟨.mov .q (.mem (fromReg .r13 0)) (.imm 0), 8⟩
def zeroStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
def zeroExitCode : List Instr := [zeroFlag, zeroStatus]
def zeroExit (s : Cpu) : Cpu := run zeroExitCode s

def zeroTrace (base flag : Val) : List Event :=
  [(base + 504#64, zeroFlag, [⟨true, flag, 8⟩]), (base + 512#64, zeroStatus, [])]

theorem zero_checked : checkedFragment decode image 504 zeroExitCode = true := by decide +kernel

theorem zero_store (s : Cpu) (live : s.ms = none) :
    step zeroFlag s = {s with mem := s.mem.writeSize .q (s.regs.get .r13) 0, rip := s.rip + 8#64} := by
  simp [zeroFlag, step, Cpu.stopped, live, Op.lockIllegal, Cpu.writeOperand, Cpu.readOperand,
    Cpu.setRip, wellFormed2, Operand.isMem, Cpu.writeMem, Ea.addr, Ea.offset, fromReg, Cpu.getReg, Value.trunc_q]

theorem zero_exit (s : Cpu) (live : s.ms = none) :
    zeroExit s = {s with mem := s.mem.writeSize .q (s.regs.get .r13) 0, regs := s.regs.set .rax 0, rip := s.rip + 13#64} := by
  simp only [zeroExit, zeroExitCode, zeroStatus, run, List.foldl_cons, List.foldl_nil]
  rw [Crypto.Kzg.Challenge.X86_64.move_imm_d _ .rax 0 5 (by rw [zero_store _ live]; exact live)]
  rw [zero_store _ live, BitVec.add_assoc]
  rfl

theorem zero_replay {scope base s auth} (pc : s.rip = base + 504#64) (live : s.ms = none)
    (text : loaded image base s) (code : CodeAuthority image base auth)
    (rights : ScopedAuthority scope auth)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (writable : ∀ j < 8, canonical (s.regs.get .r13 + BitVec.ofNat 64 j) = true ∧
      auth.writable (s.regs.get .r13 + BitVec.ofNat 64 j)) :
    Replay scope s (zeroTrace base (s.regs.get .r13)) (zeroExit s) := by
  have obs : Crypto.BlsFpNeg.X86_64.localAccesses s zeroFlag =
      some [⟨true, s.regs.get .r13, 8⟩] := by
    simp [zeroFlag, fromReg, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset]
  have grants : observedDataGrants auth zeroExitCode s := by
    refine ⟨⟨_, obs, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
    intro a found p h
    rw [List.mem_singleton] at found
    subst a
    obtain ⟨j, n, rfl⟩ := h
    exact writable j n
  have endLive : (zeroExit s).ms = none := by rw [zero_exit s live]; exact live
  obtain ⟨events, replay⟩ := (fragmentPlacement_fromText zero_checked pc text code grants endLive).replay
  have seen : events = zeroTrace base (s.regs.get .r13) := by
    rw [seed_events replay]
    change Crypto.SHA512Block.X86_64.blockObservation zeroExitCode s = _
    unfold zeroExitCode
    simp only [Crypto.SHA512Block.X86_64.blockObservation, obs, Option.getD_some,
      zeroTrace, zero_store s live, pc, BitVec.add_assoc]
    rfl
  exact seen ▸ Replay.ofSign (Crypto.Ed25519.Sign.X86_64.Replay.ofSeed replay rights owned)

theorem EntryInput.zeroFlagRun {profile base scope root t events} (c : EntryInput profile base scope root)
    (ran : Replay scope root events t) (regs : OuterRegisters root t) (pc : t.rip = base + 504#64)
    (live : t.ms = none) :
    Replay scope t (zeroTrace base (root.regs.get .rcx)) (zeroExit t) ∧
    OuterRegisters root (zeroExit t) ∧ (zeroExit t).rip = base + 517#64 ∧
    (zeroExit t).regs.get .rax = 0 ∧ (zeroExit t).ms = none ∧
    (zeroExit t).mem = t.mem.writeSize .q (root.regs.get .rcx) 0 := by
  have run := zero_replay pc live (c.rootBytes ran) c.textAuthority c.localScoped c.ownsText (by
    intro j fit
    rw [regs.flag]
    have h := caller_region_contains_offset (flagRegion root) c.flagValid j fit
    exact ⟨c.frameInput.canonical _ (.inr (c.flagOwned _ h)), c.flagOwned _ h, c.flagWrite _ h⟩)
  rw [regs.flag] at run
  refine ⟨run, ?_, ?_, ?_, ?_, ?_⟩
  · apply regs.preserve
    · rw [zero_exit t live]; exact Regs.get_set_ne t.regs .rax .rsp 0 (by decide)
    · intro r
      rw [zero_exit t live]
      exact Regs.get_set_ne _ _ _ _ (by revert r; decide)
  · rw [zero_exit t live]
    change t.rip + 13#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · rw [zero_exit t live]; exact Regs.get_set_same t.regs .rax 0
  · rw [zero_exit t live]; exact live
  · rw [zero_exit t live, regs.flag]

#print axioms EntryInput.zeroFlagRun

end Crypto.Ed25519.Verify.X86_64
