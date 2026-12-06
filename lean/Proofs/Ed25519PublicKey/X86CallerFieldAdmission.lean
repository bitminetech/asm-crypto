import Proofs.Ed25519PublicKey.X86CallerPointCoreEntry

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (FieldOperation)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted)
open Crypto.X25519.Mul.X86_64 (SpanOutside stackBase)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)

def FieldReadBytes (auth : Authority) (base : Val) (n : Nat) : Prop :=
  ∀ j < n, canonical (base + BitVec.ofNat 64 j) = true ∧ auth.readable (base + BitVec.ofNat 64 j)

def FieldWriteBytes (auth : Authority) (base : Val) (n : Nat) : Prop :=
  ∀ j < n, canonical (base + BitVec.ofNat 64 j) = true ∧ auth.writable (base + BitVec.ofNat 64 j)

theorem fieldDataRead {auth : Authority} {base : Val} {n : Nat} (grant : FieldReadBytes auth base n)
    (off : Nat) (fit : off + 8 ≤ n) :
    DataPermitted auth ⟨false, base + BitVec.ofNat 64 off, 8⟩ := by
  intro p h
  obtain ⟨j, small, eq⟩ := h
  change j < 8 at small
  subst p
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant _ (by omega)

theorem fieldDataWrite {auth : Authority} {base : Val} {n : Nat} (grant : FieldWriteBytes auth base n)
    (off : Nat) (fit : off + 8 ≤ n) :
    DataPermitted auth ⟨true, base + BitVec.ofNat 64 off, 8⟩ := by
  intro p h
  obtain ⟨j, small, eq⟩ := h
  change j < 8 at small
  subst p
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant _ (by omega)

structure FieldCallMemory (op : FieldOperation) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : fieldLoaded op base s
  code : CodeAuthority (fieldImage op) base auth
  pc : s.rip = base
  live : s.ms = none
  left : FieldReadBytes auth (s.regs.get .rsi) 32
  right : FieldReadBytes auth (s.regs.get .rdx) 32
  destination : FieldWriteBytes auth (s.regs.get .rdi) 32
  link : FieldReadBytes auth (s.regs.get .rsp) 8
  linkCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  linkApart : ∀ j : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat
  scratchRead : op = .mul → FieldReadBytes auth (stackBase s) 64
  scratchWrite : op = .mul → FieldWriteBytes auth (stackBase s) 64
  leftApart : op = .mul → SpanOutside (s.regs.get .rsi) (stackBase s)
  rightApart : op = .mul → SpanOutside (s.regs.get .rdx) (stackBase s)

set_option maxRecDepth 8192 in
theorem fieldCall_fromMemory {op base auth s} (mem : FieldCallMemory op base auth s) :
    FieldPlacement op base auth s := by
  refine ⟨mem.pc, mem.live, mem.text, mem.code.separate, ?_, ?_, ?_⟩
  · intro h
    subst op
    exact ⟨by rw [← fieldImages_checked.1]; exact mem.code.code,
      mem.left, mem.right, mem.destination, mem.link⟩
  · intro h
    subst op
    exact ⟨by rw [← fieldImages_checked.2.1]; exact mem.code.code,
      mem.left, mem.right, mem.destination, mem.link⟩
  · intro h
    have grants : Crypto.X25519.Mul.X86_64.Grants auth s := by
      refine ⟨⟨fun i => fieldDataRead mem.left _ ?_, fun i => fieldDataRead mem.right _ ?_⟩,
        (fun i => fieldDataRead (mem.scratchRead h) _ ?_), (fun i => fieldDataWrite (mem.scratchWrite h) _ ?_),
        (fun i => fieldDataWrite mem.destination _ ?_), ?_⟩
      all_goals first | exact by simpa only [BitVec.add_zero] using fieldDataRead mem.link 0 (by decide)
                      | have fit := i.isLt; omega
    subst op
    exact ⟨mem.code, grants, mem.leftApart rfl, mem.rightApart rfl, mem.linkCanonical, mem.linkApart⟩

end Crypto.Ed25519.PublicKey.X86_64
