import Proofs.Ed25519PublicKey.X86CallerPointOutput

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots releaseFrame release_step return_run restored_live)
open Crypto.X86_64.FieldReplay (loaded)

def powerCopyBytes (n : Nat) : Nat := if n = 0 then 0 else 9 * n - 1

private theorem powerCopyStepCursor (s : Cpu) (i : Fin 4) (live : s.ms = none) :
    (run (stackCopyWord 32 i.val) s).rip =
      s.rip + BitVec.ofNat 64 (powerCopyBytes (i.val + 1) - powerCopyBytes i.val) := by
  let a := step (stackCopyRead (32 + 8 * i.val)) s
  have read := stackCopyRead_effect s (32 + 8 * i.val) live
  have active : a.ms = none := (congrArg Cpu.ms read).trans live
  have store := stackCopyWrite_effect a (8 * i.val) active
  change (step (stackCopyWrite (8 * i.val)) a).rip = _
  rw [store, show a.rip = _ from congrArg Cpu.rip read, BitVec.add_assoc, ← BitVec.ofNat_add]
  have sizes := (show ∀ i : Fin 4,
    (stackCopyRead (32 + 8 * i.val)).len + (stackCopyWrite (8 * i.val)).len =
      powerCopyBytes (i.val + 1) - powerCopyBytes i.val by decide +kernel) i
  simp only [sizes]

private structure PowerCopyPrefixRun (image : List (Array UInt8)) (base : Val) (auth : Authority) (s : Cpu) (n : Nat) : Prop where
  text : loaded image base (stackCopyPrefix s 32 n)
  placement : MachineSeedAccess pointDecode image base auth s ((List.range n).flatMap (stackCopyWord 32))
  pc : (stackCopyPrefix s 32 n).rip = base + BitVec.ofNat 64 (162 + powerCopyBytes n)
  live : (stackCopyPrefix s 32 n).ms = none
  stack : (stackCopyPrefix s 32 n).regs.get .rsp = s.regs.get .rsp
  output : (stackCopyPrefix s 32 n).regs.get .rbx = s.regs.get .rbx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem powerCopyPrefix_fromMemory {image base auth s}
    (imageOK : ∀ i : Fin 4,
      checkedFragment pointDecode image (162 + powerCopyBytes i.val) (stackCopyWord 32 i.val) = true)
    (code : CodeAuthority image base auth)
    (text : loaded image base s) (pc : s.rip = base + 162#64) (live : s.ms = none)
    (read : FieldReadBytes auth (s.regs.get .rsp + 32#64) 32)
    (write : FieldWriteBytes auth (s.regs.get .rbx) 32) (n : Nat) (fit : n ≤ 4) :
    PowerCopyPrefixRun image base auth s n := by
  induction n with
  | zero => exact ⟨text, .nil _, pc, live, rfl, rfl⟩
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    let prior := stackCopyPrefix s 32 n
    have old := ih (by omega)
    have step := stackCopyWord_effect prior 32 n old.live
    have grant := stackCopyWord_granted prior auth 32 n 32 old.live
      ((congrArg (· + 32#64) old.stack).symm ▸ read) (old.output.symm ▸ write) (by omega)
    have place := fragmentPlacement_fromText (imageOK i) old.pc old.text code grant step.live
    have all : MachineSeedAccess pointDecode image base auth s ((List.range (n + 1)).flatMap (stackCopyWord 32)) := by
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact stackCopyAccess_append old.placement ((stackCopyPrefix_code s 32 n) ▸ place)
    have next : (stackCopyPrefix s 32 (n + 1)).rip = base + BitVec.ofNat 64 (162 + powerCopyBytes (n + 1)) := by
      change (run (stackCopyWord 32 n) prior).rip = _
      rw [powerCopyStepCursor prior i old.live, show prior.rip = _ from old.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      have monotone : powerCopyBytes n ≤ powerCopyBytes (n + 1) := by
        unfold powerCopyBytes
        split <;> split <;> omega
      have size : 162 + powerCopyBytes n + (powerCopyBytes (n + 1) - powerCopyBytes n) = 162 + powerCopyBytes (n + 1) := by omega
      rw [show i.val = n from rfl, size]
    exact ⟨fragment_keepsText place code old.text, all, next, step.live, step.stack.trans old.stack, step.output.trans old.output⟩

structure PowerCopyRunFor (image : List (Array UInt8)) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded image base (run powerOutputCode s)
  placement : MachineSeedAccess pointDecode image base auth s powerOutputCode
  pc : (run powerOutputCode s).rip = base + 197#64
  live : (run powerOutputCode s).ms = none
  stack : (run powerOutputCode s).regs.get .rsp = s.regs.get .rsp

theorem powerCopy_fromImage {image base auth s}
    (imageOK : ∀ i : Fin 4,
      checkedFragment pointDecode image (162 + powerCopyBytes i.val) (stackCopyWord 32 i.val) = true)
    (code : CodeAuthority image base auth)
    (text : loaded image base s) (pc : s.rip = base + 162#64) (live : s.ms = none)
    (read : FieldReadBytes auth (s.regs.get .rsp + 32#64) 32)
    (write : FieldWriteBytes auth (s.regs.get .rbx) 32) : PowerCopyRunFor image base auth s := by
  have copy := powerCopyPrefix_fromMemory imageOK code text pc live read write 4 (by decide)
  have state := powerCopy_code s
  have codeEq : powerOutputCode = (List.range 4).flatMap (stackCopyWord 32) := by decide +kernel
  exact ⟨state.symm ▸ copy.text, codeEq.symm ▸ copy.placement, state.symm ▸ copy.pc, state.symm ▸ copy.live,
    state.symm ▸ copy.stack⟩

abbrev PowerCopyRun := PowerCopyRunFor powerImage

theorem callerPowerCopy_fromMemory {base auth s} (code : CodeAuthority powerImage base auth)
    (text : loaded powerImage base s) (pc : s.rip = base + 162#64) (live : s.ms = none)
    (read : FieldReadBytes auth (s.regs.get .rsp + 32#64) 32)
    (write : FieldWriteBytes auth (s.regs.get .rbx) 32) : PowerCopyRun base auth s :=
  powerCopy_fromImage (by decide +kernel) code text pc live read write

structure PowerRestoreMemoryFor (image : List (Array UInt8)) (offset : Nat) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded image base s
  code : CodeAuthority image base auth
  pc : s.rip = base + BitVec.ofNat 64 offset
  live : s.ms = none
  link : canonical (s.mem.readSize .q (s.regs.get .rsp + 72#64 + 48#64)) = true
  stack : FieldReadBytes auth (s.regs.get .rsp + 72#64) 56

abbrev PowerRestoreMemory := PowerRestoreMemoryFor powerImage 197

set_option maxRecDepth 8192 in
theorem powerRestore_fromImage {image offset base auth s}
    (checked : checkedFragment pointDecode image offset powerRestore = true)
    (input : PowerRestoreMemoryFor image offset base auth s) :
    MachineSeedAccess pointDecode image base auth s powerRestore := by
  have grants : observedDataGrants auth powerRestore s := by
    change observedDataGrants auth (returnCode 72#64 4) s
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [release_step s 72#64 4 input.live]
    apply popAccesses (s := releaseFrame s 72#64 4) returnSlots input.live
      (by intro slot h; simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    have sp : (releaseFrame s 72#64 4).regs.get .rsp = s.regs.get .rsp + 72#64 := by
      simp only [releaseFrame, Regs.get_set_same]
    rw [sp]
    exact input.stack j fit
  have done : (run powerRestore s).ms = none :=
    (congrArg Cpu.ms (return_run s 72#64 4 input.live input.link)).trans
      ((restored_live s 72#64 4).trans input.live)
  exact fragmentPlacement_fromText checked input.pc input.text input.code grants done

theorem callerPowerRestore_fromMemory {base auth s} (input : PowerRestoreMemory base auth s) :
    PowerAccess base auth s powerNativeRestore := by
  let ready := powerStatusReady s
  have view := powerStatus_frame s input.live
  have pc : ready.rip = base + BitVec.ofNat 64 199 := by
    rw [show ready.rip = _ from view.2.2.1, input.pc, BitVec.add_assoc]
    rfl
  have zero : PowerAccess base auth s [powerStatus] :=
    fragmentPlacement_fromText (off := 197) (by decide +kernel) input.pc input.text input.code
      ⟨⟨[], rfl, by simp⟩, trivial⟩ view.2.2.2
  have text := fragment_keepsText zero input.code input.text
  have after : PowerRestoreMemoryFor powerImage 199 base auth ready := ⟨text, input.code, pc, view.2.2.2,
    by rw [show ready.mem = _ from view.1, show ready.regs.get .rsp = _ from view.2.1]; exact input.link,
    by rw [show ready.regs.get .rsp = _ from view.2.1]; exact input.stack⟩
  have ret := powerRestore_fromImage (by decide +kernel) after
  exact stackCopyAccess_append zero ret

end Crypto.Ed25519.PublicKey.X86_64
