import Proofs.Ed25519PublicKey.X86SharedSHAFragment
import Proofs.Ed25519PublicKey.X86ExpandSuffixAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step return_run restored_live)
open Crypto.X86_64.FieldReplay (loaded)

private def publicZero : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩

private theorem publicZero_step (s : Cpu) (live : s.ms = none) :
    step publicZero s = {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64} := by
  unfold publicZero
  rw [step_mov_reg_imm _ _ _ live]
  rfl

structure PublicKeyRestoreMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded publicKeyImage base s
  code : CodeAuthority publicKeyImage base auth
  pc : s.rip = base + 66#64
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + 200#64 + 48#64)) = true
  saved : ∀ j < 56, canonical (s.regs.get .rsp + 200#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + 200#64 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem publicKeyRestore_fromMemory {base auth s} (entry : PublicKeyRestoreMemory base auth s) :
    PublicAccess base auth s publicKeyRestore := by
  let masked := step publicZero s
  have status := publicZero_step s entry.live
  have active : masked.ms = none := (congrArg Cpu.ms status).trans entry.live
  have stack : masked.regs.get .rsp = s.regs.get .rsp := by
    rw [show masked = _ from status, Regs.get_set_ne _ _ _ _ (by decide)]
  have memory : masked.mem = s.mem := by rw [show masked = _ from status]
  have formed : canonical (masked.mem.readSize .q (masked.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [memory, stack]
    exact entry.link
  have tail : observedDataGrants auth (returnCode 200#64 7) masked := by
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [release_step masked 200#64 7 active]
    apply popAccesses (s := releaseFrame masked 200#64 7) returnSlots active
      (by
        intro slot h
        simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    have base : (releaseFrame masked 200#64 7).regs.get .rsp = s.regs.get .rsp + 200#64 := by
      simp only [releaseFrame, Regs.get_set_same, stack]
    rw [base]
    exact entry.saved j fit
  have grants : observedDataGrants auth publicKeyRestore s := ⟨⟨[], rfl, by simp⟩, tail⟩
  have awake : (run publicKeyRestore s).ms = none :=
    (congrArg Cpu.ms (return_run masked 200#64 7 active formed)).trans
      ((restored_live masked 200#64 7).trans active)
  exact fragmentPlacement_fromText (off := 66) (by decide +kernel) entry.pc entry.text entry.code grants awake

end Crypto.Ed25519.PublicKey.X86_64
