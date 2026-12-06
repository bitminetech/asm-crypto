import Proofs.Ed25519PublicKey.X86LinkedPoints
import Proofs.X25519Mul.X86Trace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Ed25519.PublicKey.RISCV64 (FieldOperation)

structure FieldPublicAddresses (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  left : s.regs.get .rsi = t.regs.get .rsi
  right : s.regs.get .rdx = t.regs.get .rdx
  destination : s.regs.get .rdi = t.regs.get .rdi

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
theorem field_linkedTracePublic_count {windows base authS authT s t} (field : FieldOperation)
    (one : FieldPlacement field (imageBase windows base (fieldRoutine field)) authS s)
    (two : FieldPlacement field (imageBase windows base (fieldRoutine field)) authT t)
    (same : FieldPublicAddresses s t) :
    ∃ events, LinkedReplay windows base authS s events (execute (fieldOperations field) s) ∧
      LinkedReplay windows base authT t events (execute (fieldOperations field) t) ∧
      events.length = (fieldOperations field).length := by
  have pc := one.entry.trans two.entry.symm
  cases field
  · obtain ⟨es, a⟩ := field_replays .add _ _ _ one
    obtain ⟨_, b⟩ := field_replays .add _ _ _ two
    have aa := a
    have bb := b
    rw [show fieldImage .add = _ from fieldImages_checked.1] at aa bb
    have trace := Crypto.X25519.Add.X86_64.public_trace aa bb
      ⟨pc, same.left, same.right, same.destination, same.stack⟩
    exact ⟨es, LinkedReplay.fromField (routine := .fieldAdd) (fun _ => rfl) a,
      trace.symm ▸ LinkedReplay.fromField (routine := .fieldAdd) (fun _ => rfl) b, a.event_count⟩
  · obtain ⟨es, a⟩ := field_replays .sub _ _ _ one
    obtain ⟨_, b⟩ := field_replays .sub _ _ _ two
    have aa := a
    have bb := b
    rw [show fieldImage .sub = _ from fieldImages_checked.2.1] at aa bb
    have trace := Crypto.Curve25519Sub.X86_64.public_trace aa bb
      ⟨pc, same.left, same.right, same.destination, same.stack⟩
    exact ⟨es, LinkedReplay.fromField (routine := .fieldSub) (fun _ => rfl) a,
      trace.symm ▸ LinkedReplay.fromField (routine := .fieldSub) (fun _ => rfl) b, a.event_count⟩
  · obtain ⟨es, a⟩ := field_replays .mul _ _ _ one
    obtain ⟨_, b⟩ := field_replays .mul _ _ _ two
    have aa := a
    have bb := b
    rw [show fieldImage .mul = _ from fieldImages_checked.2.2.1] at aa bb
    have ua := one.mul rfl
    have ub := two.mul rfl
    have trace := Crypto.X25519.Mul.X86_64.public_trace aa bb
      ⟨pc, same.stack, same.left, same.right, same.destination⟩ one.live two.live ua.left ua.right ub.left ub.right
    exact ⟨es, LinkedReplay.fromMultiply (routine := .fieldMul) (fun _ => rfl) a,
      trace.symm ▸ LinkedReplay.fromMultiply (routine := .fieldMul) (fun _ => rfl) b, a.event_count⟩

set_option maxRecDepth 8192 in
theorem field_linkedTracePublic {windows base authS authT s t} (field : FieldOperation)
    (one : FieldPlacement field (imageBase windows base (fieldRoutine field)) authS s)
    (two : FieldPlacement field (imageBase windows base (fieldRoutine field)) authT t)
    (same : FieldPublicAddresses s t) :
    ∃ events, LinkedReplay windows base authS s events (execute (fieldOperations field) s) ∧
      LinkedReplay windows base authT t events (execute (fieldOperations field) t) := by
  obtain ⟨events, a, b, _⟩ := field_linkedTracePublic_count field one two same
  exact ⟨events, a, b⟩

end Crypto.Ed25519.PublicKey.X86_64
