import Proofs.Ed25519PublicKey.X86ReboundLateFrame
import Proofs.Ed25519PublicKey.X86ReboundRootReturn

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (returnCode savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (reference)

structure RootReturnResources (auth : Authority) (s : Cpu) : Prop where
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  read : FieldReadBytes auth (s.regs.get .rsp) 8

structure ReboundResult (s out : Cpu) (seed : Vector UInt8 32) : Prop where
  output : fieldAt out (s.regs.get .rsi) = reference seed
  abi : PublicKeyABI s out

private theorem keptReturnWord {windows base auth root after es}
    (r : LateResources windows base auth root) (trace : Replay windows base auth root es after) :
    after.mem.readSize .q (root.regs.get .rsp) = root.mem.readSize .q (root.regs.get .rsp) := by
  apply Mem.readN_congr
  intro j fit
  let p := root.regs.get .rsp + BitVec.ofNat 64 j
  have size : j < (incomingReturn (x86Profile windows) (root.regs.get .rsp)).bytes := by cases windows <;> exact fit
  have incoming : (incomingReturn (x86Profile windows) (root.regs.get .rsp)).Contains p := by
    cases windows <;> exact caller_region_contains_offset _ r.geometry.returnValid j size
  have held : (publicKeyScope windows base root).shared p := .inr (.inr (.inr incoming))
  exact trace.keepsReadOnly p (fun w => r.geometry.separates p held (r.rights.write p w))

private theorem returnStackReads {windows base auth} {root after : Cpu}
    (r : LateResources windows base auth root)
    (incoming : RootReturnResources auth root)
    (stack : after.regs.get .rsp = root.regs.get .rsp - 248#64) :
    FieldReadBytes auth (after.regs.get .rsp + 200#64) 56 := by
  intro j fit
  have addr : after.regs.get .rsp + 200#64 = savedBase root := by
    rw [stack, savedBase]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  rw [addr]
  by_cases saved : j < 48
  · rw [reboundSavedSlot]
    exact r.pointMemory.readable (1368 + j) (by omega)
  · have same : savedBase root + BitVec.ofNat 64 j =
        root.regs.get .rsp + BitVec.ofNat 64 (j - 48) := by
      have n : j = 48 + (j - 48) := by omega
      conv_lhs => rw [n]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, savedBase, BitVec.sub_add_cancel]
    rw [same]
    exact incoming.read (j - 48) (by omega)

set_option maxRecDepth 8192 in
theorem reboundEpilogue {windows base auth root after seed es}
    (r : LateResources windows base auth root) (entry : PublicKeyEntryMemory base auth root)
    (incoming : RootReturnResources auth root)
    (trace : Replay windows base auth root es after)
    (pc : after.rip = base + 66#64) (stack : after.regs.get .rsp = root.regs.get .rsp - 248#64)
    (live : after.ms = none)
    (bytes : ∀ i : Fin 48, after.mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      (publicSaved root).mem.read (savedBase root + BitVec.ofNat 64 i.val))
    (answer : fieldAt after (root.regs.get .rsi) = reference seed) :
    Replay windows base auth after (observeScalarCode publicKeyRestore after) (run publicKeyRestore after) ∧
      ReboundResult root (run publicKeyRestore after) seed := by
  have link := keptReturnWord r trace
  have legal : canonical (after.mem.readSize .q (after.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [stack, BitVec.add_assoc, show 200#64 + 48#64 = 248#64 from rfl, BitVec.sub_add_cancel, link]
    exact incoming.link
  have frame := reboundRootSavedFrame entry.live live stack bytes link incoming.link
  obtain ⟨ran, abi, mem⟩ := reboundRootRestore entry trace pc live legal (returnStackReads r incoming stack) frame
  have output : fieldAt (run publicKeyRestore after) (root.regs.get .rsi) = fieldAt after (root.regs.get .rsi) := by
    unfold fieldAt Crypto.X25519.Add.X86_64.memoryWords
    rw [mem]
  exact ⟨ran, output.trans answer, abi⟩

private theorem markerShape (s : Cpu) (live : s.ms = none) :
    let u := markPublicKeyResult s
    u.rip = s.rip + 5#64 ∧ u.regs.get .rsp = s.regs.get .rsp ∧ u.ms = none := by
  unfold markPublicKeyResult
  rw [step_mov_reg_imm _ _ _ live]
  exact ⟨rfl, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), live⟩

theorem reboundEpilogue_observed {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    observeScalarCode publicKeyRestore s = observeScalarCode publicKeyRestore t := by
  let i : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩
  have s' := markerShape s ls
  have t' := markerShape t lt
  have nextPC := s'.1.trans ((congrArg (· + 5#64) pc).trans t'.1.symm)
  have nextSP := s'.2.1.trans (stack.trans t'.2.1.symm)
  have suffix := callerReturn_tracePublic 200 7 nextPC nextSP s'.2.2 t'.2.2
  change ((s.rip, i, []) : Event) :: observeScalarCode (returnCode 200#64 7) (markPublicKeyResult s) =
    ((t.rip, i, []) : Event) :: observeScalarCode (returnCode 200#64 7) (markPublicKeyResult t)
  exact congrArg₂ List.cons (congrArg (fun p => (p, i, [])) pc) suffix

end Crypto.Ed25519.PublicKey.X86_64.Rebound
