import Proofs.Ed25519PublicKey.X86SHAUpdateReturnAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (ObservedByte)
open Crypto.BlsFpNeg.X86_64 (local_memory_effect)
open Crypto.ARM64.Imported (DataAccess)

private theorem updateReplay_keepsRead {base auth s out code events}
    (path : MachineSeedReplay seedDecode updateImage base auth s code events out) (p : Val)
    (outside : ∀ e ∈ events, ¬ObservedByte e.2.2 true p) : out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step s out i code events data live _ form observed _ _ ih =>
    obtain ⟨effect, touched, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
    have same : (step i s).mem.read p = s.mem.read p := by
      rw [memory]
      exact effect.frame s.mem p (fun hit => outside _ List.mem_cons_self (touched p hit))
    exact (ih (fun e hit => outside e (List.mem_cons_of_mem _ hit))).trans same

private theorem updateReplay_observation {base auth s out code events}
    (path : MachineSeedReplay seedDecode updateImage base auth s code events out) :
    events = blockObservation code s := by
  induction path with
  | nil => rfl
  | step _ _ _ observed _ _ ih => simp only [blockObservation, observed, Option.getD_some, ih]

set_option maxRecDepth 8192 in
theorem updateFragment_keepsRead {base auth s code}
    (access : UpdateAccess base auth s code) (p : Val)
    (outside : ¬ObservedByte ((blockObservation code s).flatMap (fun e => e.2.2)) true p) :
    (run code s).mem.read p = s.mem.read p := by
  obtain ⟨_, trace, _⟩ := seedReplay_matched access access rfl
  apply updateReplay_keepsRead trace p
  intro e present seen
  rw [updateReplay_observation trace] at present
  obtain ⟨a, member, write, addr⟩ := seen
  exact outside ⟨a, List.mem_flatMap.mpr ⟨e, present, member⟩, write, addr⟩

private theorem noPartial_noData (s : Cpu) : (blockObservation updateNoPartialCode s).flatMap (fun e => e.2.2) = [] := rfl
private theorem noBlocks_noData (s : Cpu) : (blockObservation updateNoBlocksCode s).flatMap (fun e => e.2.2) = [] := rfl
private theorem args_noData (s : Cpu) : (blockObservation updateCopyArgsCode s).flatMap (fun e => e.2.2) = [] := rfl

private theorem pointOut (p dst : Val) (away : 8 ≤ (p - dst).toNat) :
    ¬ObservedByte [⟨true, dst, 8⟩] true p := by
  rintro ⟨a, h, _, j, fit, eq⟩
  rw [List.mem_singleton] at h
  subst a
  subst p
  change j < 8 at fit
  rw [Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at away
  omega

set_option maxRecDepth 8192 in
theorem updateCopyStart_fromDescriptor {base auth s} (front : SHAUpdateCopyFront base auth s) (p : Val) :
    (updateCopyStart s).mem.read p = (updateDescriptor s).mem.read p := by
  have args := updateFragment_keepsRead front.args p (by rw [args_noData]; simp [ObservedByte])
  have blocks := updateFragment_keepsRead front.noBlocks p (by rw [noBlocks_noData]; simp [ObservedByte])
  have skipped := updateFragment_keepsRead front.noPartial p (by rw [noPartial_noData]; simp [ObservedByte])
  exact args.trans (blocks.trans skipped)

open Crypto.HMACSHA256.X86_64 (savedBase)

set_option maxRecDepth 8192 in
theorem updateCopied_keepsSave {base auth s} (data : SeedUpdateData s) (front : SHAUpdateCopyFront base auth s) (p : Val)
    (count : 8 ≤ (p - (s.regs.get .rdi + 64#64)).toNat)
    (copy : 32 ≤ (p - (s.regs.get .rdi + 72#64)).toNat) :
    (updateCopied s).mem.read p = (updateSaved s).mem.read p := by
  let start := updateCopyStart s
  let last := seedCopyPrefix start 32
  have plan := seedUpdate_control s data
  have shape := seedCopyPrefix_effect start plan.copyInput 32 (by decide)
  have test := copyTest_effect last shape.live (by rw [show last.rip = _ from shape.pc]; exact plan.copyInput.exit)
  have original : (updateCopied s).mem = last.mem := test.memory
  have savedLive : (updateSaved s).ms = none := by
    have step := Crypto.Poly1305.X86_64.caller_enter_execution s 8#64 4 data.live
    rw [show updateSaved s = _ from step, (Crypto.Poly1305.X86_64.entered_caller_state s 8#64 4).1]
    exact data.live
  have descriptor := updateFragment_keepsRead front.descriptor p (by
    rw [seedUpdateDescriptor_dataEvents _ savedLive, plan.state]
    rintro ⟨a, member, written, address⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · contradiction
    · contradiction
    · contradiction
    · exact pointOut p _ count ⟨_, by simp, written, address⟩)
  exact (congrArg (fun m : Mem => m.read p) original).trans
    ((shape.preserved p (by rw [plan.copyDest]; exact copy)).trans
      ((updateCopyStart_fromDescriptor front p).trans descriptor))

set_option maxRecDepth 8192 in
theorem updateCopied_keepsRead {base auth s} (data : SeedUpdateData s) (front : SHAUpdateCopyFront base auth s) (p : Val)
    (saved : 48 ≤ (p - savedBase s).toNat)
    (count : 8 ≤ (p - (s.regs.get .rdi + 64#64)).toNat)
    (copy : 32 ≤ (p - (s.regs.get .rdi + 72#64)).toNat) :
    (updateCopied s).mem.read p = s.mem.read p :=
  (updateCopied_keepsSave data front p count copy).trans (updateSave_read data.live p saved)

end Crypto.Ed25519.PublicKey.X86_64
