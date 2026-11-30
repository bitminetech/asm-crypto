import Proofs.ChaCha20.X86ReplayPath
import Proofs.ChaCha20.X86BlockABI
import Proofs.X86_64.PlatformFrame

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (platformState scalar_platform_frame ObservedByte)

private theorem wrapper_context (i : Instr) (s : Cpu) (live : s.ms = none)
    (form : (wrapperOp i).isSome = true) :
    blockPlatform (step i s) = blockPlatform s ∧ ∀ r, (step i s).getXmm r = s.getXmm r := by
  have context : platformState (step i s) = platformState s := by
    cases wrapper_local _ form with
    | scalar admitted => exact scalar_platform_frame i s admitted
    | call disp eq =>
      subst i
      by_cases target : canonical (s.rip + 5#64 + disp) = true
      · rw [Crypto.HMACSHA256.X86_64.direct_call _ _ live target]
        rfl
      · simp [step, Cpu.stopped, live, Cpu.halt, target, platformState]
    | copy h => subst i; contradiction
    | clear h => subst i; contradiction
    | select h => subst i; contradiction
  have vector := congrArg (·.2.2.1) context
  exact ⟨congrArg (fun (p : _) => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1.hi)) context,
    fun r => congrArg (fun v : Xmms => v.get r) vector⟩

set_option maxRecDepth 8192 in
theorem LinkedReplay.context {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Crypto.X86_64.Event} (replay : LinkedReplay base authority s code events t) :
    blockPlatform t = blockPlatform s ∧ ∀ r, savedVector r = true → t.getXmm r = s.getXmm r := by
  induction replay with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | @step s t i code events accesses live expected _ shape observe permitted replay ih =>
    have known : blockPlatform (X86.step i s) = blockPlatform s ∧
        ∀ r, savedVector r = true → (X86.step i s).getXmm r = s.getXmm r := by
      let off := (s.rip - base).toNat
      change linkedDecode off = some i at expected
      unfold linkedDecode at expected
      cases block : decodeAt off with
      | some op =>
        rw [block] at expected
        change some op = some i at expected
        cases expected
        rcases (linked_known (show linkedDecode off = some i from by simp [linkedDecode, block])).2 with v | scalar
        · exact decoded_block_context block live v
        · obtain ⟨h, frames⟩ := wrapper_context i s live scalar
          exact ⟨h, fun r _ => frames r⟩
      | none =>
        rw [block] at expected
        change (if xorOffset ≤ off then Crypto.Keccak256.instructionAt xorCode (off - xorOffset) else none) =
          some i at expected
        split at expected
        next =>
          obtain ⟨h, frames⟩ := wrapper_context i s live (decoded_wrapper_form expected)
          exact ⟨h, fun r _ => frames r⟩
        next => contradiction
    exact ⟨ih.1.trans known.1, fun r hr => (ih.2 r hr).trans (known.2 r hr)⟩

theorem LinkedReplay.keeps_unwritable {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Crypto.X86_64.Event} (replay : LinkedReplay base authority s code events t)
    (address : Val) (readonly : ¬authority.writable address) : t.mem.read address = s.mem.read address := by
  induction replay with
  | nil => rfl
  | @step s t i code events accesses live expected fetched form observe permit replay ih =>
    have outside (a : Crypto.ARM64.Imported.DataAccess) (seen : a ∈ accesses)
        (writes : a.write = true) : ¬ Crypto.X86_64.DataByte a address := by
      intro covered
      exact readonly (by simpa only [writes, if_true] using (permit.2 a seen address covered).2)
    apply ih.trans
    rcases form with simd | scalar
    · exact block_memory_outside i s simd live accesses observe address outside
    · obtain ⟨effect, touches, write, _⟩ :=
        wrapper_memory_effect i s s.mem accesses scalar live observe (fun _ _ => rfl)
      rw [write]
      exact effect.frame _ _ (fun h => by
        obtain ⟨a, seen, writes, covered⟩ := touches address h
        exact outside a seen writes covered)

end Crypto.ChaCha20.X86_64
