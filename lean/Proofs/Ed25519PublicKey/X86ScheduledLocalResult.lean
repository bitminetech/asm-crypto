import Proofs.Ed25519PublicKey.X86LinkedScheduling

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.PublicKey (reference)

private theorem output_agrees {windows base s t} {m : Mem}
    (valid : (outputRegion (s.regs.get .rsi)).Valid)
    (same : KeepsBorrowed (publicKeyScope windows base s) t.mem.read m.read) :
    fieldAt {t with mem := m} (s.regs.get .rsi) = fieldAt t (s.regs.get .rsi) := by
  let dst := s.regs.get .rsi
  have word (off : Nat) (bound : off ≤ 24) :
      m.readSize .q (dst + BitVec.ofNat 64 off) = t.mem.readSize .q (dst + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    change j < 8 at hj
    have inside := caller_region_contains_offset (outputRegion dst) valid (off + j)
      (by change off + j < 32; omega)
    exact same _ (.inr (.inr inside))
  have a : m.readSize .q dst = t.mem.readSize .q dst := by simpa using word 0 (by decide)
  have b : m.readSize .q (dst + 8#64) = t.mem.readSize .q (dst + 8#64) := word 8 (by decide)
  have c : m.readSize .q (dst + 16#64) = t.mem.readSize .q (dst + 16#64) := word 16 (by decide)
  have d : m.readSize .q (dst + 24#64) = t.mem.readSize .q (dst + 24#64) := word 24 (by decide)
  change fieldAt {t with mem := m} dst = fieldAt t dst
  unfold fieldAt memoryWords
  change (Crypto.X25519.Add.Words.mk (m.readSize .q dst) (m.readSize .q (dst + 8#64))
    (m.readSize .q (dst + 16#64)) (m.readSize .q (dst + 24#64))).bytes = _
  rw [a, b, c, d] <;> rfl

set_option maxRecDepth 8192 in
theorem liftResult {windows base authority s serial seed events}
    (path : LinkedReplay windows base authority s events serial)
    (answer : fieldAt serial (s.regs.get .rsi) = reference seed) (abi : PublicKeyABI s serial)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) authority)
    (env : Environment (publicKeyScope windows base s)) :
    ∃ out, LinkedSchedule windows base authority env 0 s events out ∧
      fieldAt out (s.regs.get .rsi) = reference seed ∧ PublicKeyABI s out ∧
      platformState out = platformState s ∧
      ∀ p, (publicKeyScope windows base s).shared p → out.mem.read p = s.mem.read p := by
  obtain ⟨memory, schedule, same⟩ := path.scheduled rights (publicKeyScope_code geometry) env 0 s.mem (fun _ _ => rfl)
  refine ⟨{serial with mem := memory}, schedule, (output_agrees geometry.outputValid same).trans answer,
    ⟨abi.rsp, abi.link, abi.regs, abi.status, abi.live⟩, path.platform, ?_⟩
  intro p held
  exact (same p (.inl held)).trans (path.frame p (fun e present write =>
    geometry.separates p held ((path.borrowed rights e present).2.1 p write)))

attribute [local irreducible] publicKeyReturned

set_option maxRecDepth 8192 in
theorem publicKey_scheduledLocalResult {windows base authority s seed}
    (placement : PublicKeyPlacement windows base authority s)
    (data : PublicKeyReferencePlacement windows base authority s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) authority)
    (env : Environment (publicKeyScope windows base s)) :
    ∃ events out, LinkedReplay windows base authority s events (publicKeyReturned windows base s) ∧
      LinkedSchedule windows base authority env 0 s events out ∧
      fieldAt out (s.regs.get .rsi) = reference seed ∧ PublicKeyABI s out ∧
      platformState out = platformState s ∧
      ∀ p, (publicKeyScope windows base s).shared p → out.mem.read p = s.mem.read p := by
  obtain ⟨execution, answer, abi⟩ := publicKey_localResult placement data
  obtain ⟨events, path⟩ := execution.linked
  obtain ⟨out, scheduled⟩ := liftResult path answer abi geometry rights env
  exact ⟨events, out, path, scheduled⟩

end Crypto.Ed25519.PublicKey.X86_64
