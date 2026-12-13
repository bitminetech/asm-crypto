import Proofs.Ed25519Verify.X86CompareWords
import Proofs.Ed25519Verify.X86Cursor

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event MemoryEffect)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText observedDataGrants)
open Crypto.Ed25519.Sign.X86_64 (seed_events)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Native (Replay)

def report (s : Cpu) : Cpu := execute ([storeFlag] ++ doneSuccess) s

def reportTrace (base flag : Val) : List Event :=
  [(base+493#64, storeFlag, [⟨true,flag,8⟩]), (base+497#64, zeroStatus, []), (base+502#64, doneJump, [])]

theorem report_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 24#64) = true) :
    report s = {s with mem := s.mem.writeSize .q (s.regs.get .r13) (s.regs.get .rax), regs := s.regs.set .rax 0, rip := s.rip + 24#64} := by
  let t := step storeFlag s
  let u := step zeroStatus t
  have tEffect := store_flag s live
  have tLive : t.ms = none := by unfold t; rw [tEffect]; exact live
  have uEffect : u = {t with regs := t.regs.set .rax 0, rip := t.rip + 5#64} :=
    Crypto.Kzg.Challenge.X86_64.move_imm_d t .rax 0 5 tLive
  have uLive : u.ms = none := by rw [uEffect]; exact tLive
  have dst : u.rip + 2#64 + 13#64 = s.rip + 24#64 := by
    rw [uEffect, show t.rip = _ from congrArg Cpu.rip tEffect, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  change step doneJump u = _
  rw [doneJump, step_jmp_rel 13 (show Live u from uLive) (dst.symm ▸ target)]
  change {u with rip := u.rip + 2#64 + 13#64} = _
  rw [dst, uEffect, show t = _ from tEffect]

theorem report_replay {scope base s auth} (pc : s.rip = base + 493#64) (live : s.ms = none)
    (text : loaded image base s) (authText : CodeAuthority image base auth)
    (rights : ScopedAuthority scope auth)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (target : canonical (s.rip + 24#64) = true)
    (flag : ∀ j < 8, canonical (s.regs.get .r13 + BitVec.ofNat 64 j) = true ∧
      auth.writable (s.regs.get .r13 + BitVec.ofNat 64 j)) :
    Replay scope s (reportTrace base (s.regs.get .r13)) (report s) := by
  have obs : Crypto.BlsFpNeg.X86_64.localAccesses s storeFlag =
      some [⟨true, s.regs.get .r13, 8⟩] := by
    simp [storeFlag, fromReg, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset]
  have grants : observedDataGrants auth [storeFlag, zeroStatus, doneJump] s := by
    refine ⟨⟨_, obs, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    intro a found p h
    rw [List.mem_singleton] at found
    subst a
    obtain ⟨j, n, rfl⟩ := h
    exact flag j n
  have reportLive : (report s).ms = none := by rw [report_effect s live target]; exact live
  obtain ⟨events, replay⟩ :=
    (fragmentPlacement_fromText write_checked pc text authText grants reportLive).replay
  have trace : events = reportTrace base (s.regs.get .r13) := by
    rw [seed_events replay]
    let t := step storeFlag s
    let u := step zeroStatus t
    have stillLive : t.ms = none := by unfold t; rw [store_flag s live]; exact live
    have tPC : t.rip = base + 497#64 := by
      unfold t
      rw [store_flag s live]
      change s.rip + 4#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have uPC : u.rip = base + 502#64 := by
      unfold u
      rw [show step zeroStatus t = _ from Crypto.Kzg.Challenge.X86_64.move_imm_d t .rax 0 5 stillLive]
      change t.rip + 5#64 = _
      rw [tPC, BitVec.add_assoc]
      rfl
    change [(s.rip, storeFlag, (Crypto.BlsFpNeg.X86_64.localAccesses s storeFlag).getD []),
      (t.rip, zeroStatus, []), (u.rip, doneJump, [])] = _
    rw [pc, tPC, uPC, obs]
    rfl
  exact trace ▸ Replay.ofSign (Crypto.Ed25519.Sign.X86_64.Replay.ofSeed replay rights owned)

#print axioms report_replay

end Crypto.Ed25519.Verify.X86_64
