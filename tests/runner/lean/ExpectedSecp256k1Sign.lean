import Proofs.Secp256k1Sign

namespace Crypto.Secp256k1.Sign

open Crypto.Baseline
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.X86_64 (byteView)
open EthLib.Cryptography.Secp256k1 (Fn)
open EthLib.Cryptography.Rfc6979 (int2octets)

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

private def quiet : AccessEvent := ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩

private theorem quiet_allowed (b : BorrowScope) : EnvironmentAccess b quiet :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

/-- For any hash, two distinct valid keys share a public status.
    Four valid scalars suffice since each has one of three possible statuses. -/
example (hash : Vector UInt8 32) :
    ∃ a b : Vector UInt8 32, a ≠ b ∧ validKey a = true ∧ validKey b = true ∧
      (reference a hash).status = (reference b hash).status := by
  let f (i : Fin 4) := EthLib.Base.ByteOrder.toBE 32 (i.val + 1)
  have valid : ∀ i, validKey (f i) = true := by unfold f; decide +kernel
  have different : ∀ i j, i ≠ j → f i ≠ f j := by unfold f; decide +kernel
  let status (i : Fin 4) := (reference (f i) hash).status
  have possible (i : Fin 4) : status i = 0 ∨ status i = 22 ∨ status i = 23 := by
    have good : decide ((reference (f i) hash).status ≠ 4) = true :=
      (validity_status (f i) hash).symm.trans (valid i)
    unfold status
    cases h : reference (f i) hash <;> simp [h,Result.status] at good ⊢
  by_contra noPair
  have apart (i j : Fin 4) (h : i ≠ j) : status i ≠ status j :=
    fun eq => noPair ⟨_,_,different i j h,valid i,valid j,eq⟩
  have p := possible 0
  have q := possible 1
  have r := possible 2
  have s := possible 3
  have a := apart 0 1 (by decide)
  have b := apart 0 2 (by decide)
  have c := apart 0 3 (by decide)
  have d := apart 1 2 (by decide)
  have e := apart 1 3 (by decide)
  have g := apart 2 3 (by decide)
  omega

private def pinned (key hash : Vector UInt8 32) : Result :=
  let d := EthLib.Base.ByteOrder.ofBE key.toList
  if h : d < Fn.modulus then
    match EthLib.Cryptography.Secp256k1.Ecdsa.sign ⟨d,h⟩ hash with
    | .ok (r,s,_) => .signature r s
    | .error .noNonce => .noNonce
    | .error .unrecoverableNonce => .unrecoverable
    | .error _ => .invalidKey
  else .invalidKey

private theorem pinned_eq (key hash) : pinned key hash = reference key hash := by
  rfl

example : Result.invalidKey.status = 4 ∧ Result.noNonce.status = 22 ∧
    Result.unrecoverable.status = 23 ∧
    (∀ r s, (Result.signature r s).status = 0 ∧
      (Result.signature r s).output = some (int2octets r.val ++ int2octets s.val)) :=
  ⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

namespace ARM64

example {fast os base} (c : Call fast os base) : Nonempty c.Environment :=
  ⟨fun _ s => s,fun _ _ => quiet,fun _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ => quiet_allowed _⟩

example (fast : Bool) (os : SignImage.ARM64.System) :
    Stateless.Equal (secp256k1_sign.requirements fast os) := secp256k1_sign.equal fast os

example {fast os base} (c : Call fast os base) (out : Crypto.ARM64.CallFrame.State) (r : (specification fast os).result c out) :
    let result := pinned (digestAt c.cpu.mem (c.cpu.readReg64 .x0)) (digestAt c.cpu.mem (c.cpu.readReg64 .x1))
    out.cpu.readReg64 .x0 = BitVec.ofNat 64 result.status ∧
    (∀ b, result.output = some b → b.size = 64) ∧
    (∀ b, result.output = some b → ∀ i : Fin b.size,
      out.cpu.mem.read8 (c.cpu.readReg64 .x2 + BitVec.ofNat 64 i.val) = b[i.val].toBitVec) ∧
    (result.status ≠ 0 → ∀ i : Fin 64,
      out.cpu.mem.cells (c.cpu.readReg64 .x2 + BitVec.ofNat 64 i.val) =
        c.cpu.mem.cells (c.cpu.readReg64 .x2 + BitVec.ofNat 64 i.val)) ∧
    (privateStack c.cpu).bytes = 2032 ∧ out.fpcr = c.fpcr := by
  rw [pinned_eq]
  exact ⟨r.1.status,r.1.length,r.1.byte,r.1.failure,r.1.stackLimit,r.2⟩

attribute [local irreducible] expected tested rejected framed

example {fast os base} (c d : Call fast os base) (left : c.Environment) (right : d.Environment)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v trace, trace ≠ [] ∧ (specification fast os).scheduled c left trace u ∧ (specification fast os).scheduled d right trace v := by
  have moved {t ev} (p : Crypto.ARM64.Linked.LinkedExecution (program os base) c.cpu ev t) (neq : t ≠ c.cpu) : ev ≠ [] := by
    intro h
    subst ev
    cases p
    exact neq rfl
  have nonzero {t ev} (p : AcceptedPath fast os base c.authority c.fpcr c.cpu ev t) :
      ev ≠ [] := by
    cases p with
    | run head _ _ _ _ =>
      have ne := moved head (by
        intro eq
        have st := (decision c.invocation.front.entry).stack
        rw [eq] at st
        bv_omega)
      simp [ne]
  have h := c.invocation.front
  have g := d.invocation.front
  cases good : Crypto.Secp256k1.PublicKey.valid (inputValue c.cpu) with
  | false =>
    have bad := same.validity.symm.trans good
    obtain ⟨ev,p,q,limit,l,k⟩ := rejected_pair os h.entry g.entry h.code g.code
      same.stack same.key same.link good bad
    have ne := moved p (by
      intro eq
      have st := l.status
      rw [eq] at st
      have align := c.invocation.keyAligned
      bv_omega)
    obtain ⟨u,one⟩ := c.realize left (.reject p limit) (l.result good h.layout)
    obtain ⟨v,two⟩ := d.realize right (.reject q limit) (k.result bad g.layout)
    exact ⟨u,v,ev,ne,one,two⟩
  | true =>
    obtain ⟨_,_,first⟩ := h.accepted c.invocation.setup good
    obtain ⟨_,_,second⟩ := g.accepted d.invocation.setup (same.validity.symm.trans good)
    obtain ⟨_,_,ev,_,_,_,_,p,q,l,k⟩ := first.paired c.fpcr d.fpcr second same
    obtain ⟨u,one⟩ := c.realize left (.accept p) l.result
    obtain ⟨v,two⟩ := d.realize right (.accept q) k.result
    exact ⟨u,v,ev,nonzero p,one,two⟩

end ARM64

namespace X86_64

example {fast os base} (c : Call fast os base) : Nonempty c.Environment :=
  ⟨fun _ s => s.mem,fun _ _ => quiet,fun _ _ => KeepsBorrowed.refl _ _,fun _ _ => quiet_allowed _⟩

example (fast : Bool) (os : SignImage.X86_64.System) :
    Stateless.Equal (secp256k1_sign.requirements fast os) := secp256k1_sign.equal fast os

example {fast os base} (c : Call fast os base) (out : X86.Cpu) (r : (specification fast os).result c out) :
    let result := pinned (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) (digestAt (byteView c.cpu.mem) (c.cpu.regs.get .rsi))
    out.regs.get .rax = BitVec.ofNat 64 result.status ∧
    (∀ b, result.output = some b → b.size = 64) ∧
    (∀ b, result.output = some b → ∀ i : Fin b.size,
      (byteView out.mem).read8 (c.cpu.regs.get .rdx + BitVec.ofNat 64 i.val) = b[i.val].toBitVec) ∧
    (result.status ≠ 0 → ∀ i : Fin 64,
      (byteView out.mem).cells (c.cpu.regs.get .rdx + BitVec.ofNat 64 i.val) =
        (byteView c.cpu.mem).cells (c.cpu.regs.get .rdx + BitVec.ofNat 64 i.val)) ∧
    (privateStack c.cpu).bytes + (returnSlot c.cpu).bytes = 1992 := by
  rw [pinned_eq]
  exact ⟨r.status,r.length,r.byte,r.failure,r.stackLimit⟩

attribute [local irreducible] expected tested rejected framed

example {fast os base} (c d : Call fast os base) (left : c.Environment) (right : d.Environment)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v trace, trace ≠ [] ∧ (specification fast os).scheduled c left trace u ∧ (specification fast os).scheduled d right trace v := by
  have moved {t ev} (p : Crypto.X86_64.Linked.LinkedReplay (family os base) c.authority c.cpu ev t) (neq : t ≠ c.cpu) : ev ≠ [] := by
    intro h
    subst ev
    cases p
    exact neq rfl
  have nonzero {t ev} (p : AcceptedPath fast os base c.authority c.cpu ev t) :
      ev ≠ [] := by
    cases p with
    | run head _ _ _ _ =>
      have ne := moved head (by
        intro eq
        have st := (decision c.invocation.front.entry).stack
        rw [eq] at st
        bv_omega)
      simp [ne]
  have h := c.invocation.front
  have g := d.invocation.front
  cases good : Crypto.Secp256k1.PublicKey.valid (inputValue c.cpu) with
  | false =>
    have bad := same.validity.symm.trans good
    obtain ⟨ev,p,q,limit,l,k⟩ := linked_rejected_pair h.entry g.entry h.code g.code
      same.stack same.key good bad
    have ne := moved p (by
      intro eq
      have st := l.stack
      rw [eq] at st
      bv_omega)
    obtain ⟨u,one⟩ := c.realize left (.reject p limit) (l.result good h.layout)
    obtain ⟨v,two⟩ := d.realize right (.reject q limit) (k.result bad g.layout)
    exact ⟨u,v,ev,ne,one,two⟩
  | true =>
    obtain ⟨_,_,first⟩ := h.accepted c.invocation.setup good
    obtain ⟨_,_,second⟩ := g.accepted d.invocation.setup (same.validity.symm.trans good)
    obtain ⟨_,_,ev,_,_,_,_,p,q,l,k⟩ := first.paired second same
    obtain ⟨u,one⟩ := c.realize left (.accept p) l.result
    obtain ⟨v,two⟩ := d.realize right (.accept q) k.result
    exact ⟨u,v,ev,nonzero p,one,two⟩

end X86_64

namespace RISCV64

example {base} (c : SailCall base) : Nonempty c.Environment :=
  ⟨⟨fun _ s => s.mem,fun _ _ _ _ => rfl⟩,fun _ _ => quiet,fun _ _ => quiet_allowed _⟩

example :
    Stateless.Equal (secp256k1_sign.requirements) := secp256k1_sign.equal

example {base} (c : SailCall base) (out : Crypto.RISCV64.CPU) (r : specification.result c out) :
    let result := pinned (digestAt c.cpu.mem (c.cpu.reg 10)) (digestAt c.cpu.mem (c.cpu.reg 11))
    out.reg 10 = BitVec.ofNat 64 result.status ∧
    (∀ b, result.output = some b → b.size = 64) ∧
    (∀ b, result.output = some b → ∀ i : Fin b.size,
      out.mem.read8 (c.cpu.reg 12 + BitVec.ofNat 64 i.val) = b[i.val].toBitVec) ∧
    (result.status ≠ 0 → ∀ i : Fin 64,
      out.mem.cells (c.cpu.reg 12 + BitVec.ofNat 64 i.val) =
        c.cpu.mem.cells (c.cpu.reg 12 + BitVec.ofNat 64 i.val)) ∧
    (privateStack c.cpu).bytes = 2112 := by
  rw [pinned_eq]
  exact ⟨r.status,r.length,r.byte,r.failure,r.stackLimit⟩

attribute [local irreducible] expected tested rejected framed

example {base} (c d : SailCall base) (left : c.Environment) (right : d.Environment)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v trace, trace ≠ [] ∧ specification.scheduled c left trace u ∧ specification.scheduled d right trace v := by
  have moved {t ev} (p : Crypto.RISCV64.Linked.Replay (program base) c.cpu ev t) (neq : t ≠ c.cpu) : ev ≠ [] := by
    intro h
    subst ev
    cases p
    exact neq rfl
  have nonzero {t ev} (p : AcceptedPath base c.cpu ev t) :
      ev ≠ [] := by
    cases p with
    | run head _ _ _ _ =>
      have ne := moved head (by
        intro eq
        have st := (decision c.invocation.front.entry).stack
        rw [eq] at st
        bv_omega)
      simp [ne]
  have h := c.invocation.front
  have g := d.invocation.front
  cases good : Crypto.Secp256k1.PublicKey.valid (inputValue c.cpu) with
  | false =>
    have bad := same.validity.symm.trans good
    obtain ⟨ev,p,q,limit,l,k⟩ := linked_rejected_pair h.entry g.entry h.code g.code
      same.stack same.key good bad
    have ne := moved p (by
      intro eq
      have st := l.status
      rw [eq] at st
      have align := c.invocation.keyAligned
      bv_omega)
    obtain ⟨u,one⟩ := c.realize left (.reject p limit) (l.result good h.layout)
    obtain ⟨v,two⟩ := d.realize right (.reject q limit) (k.result bad g.layout)
    exact ⟨u,v,ev,ne,one,two⟩
  | true =>
    obtain ⟨_,_,first⟩ := h.accepted c.invocation.setup good
    obtain ⟨_,_,second⟩ := g.accepted d.invocation.setup (same.validity.symm.trans good)
    obtain ⟨_,_,ev,_,_,_,_,p,q,l,k⟩ := first.paired second same
    obtain ⟨u,one⟩ := c.realize left (.accept p) l.result
    obtain ⟨v,two⟩ := d.realize right (.accept q) k.result
    exact ⟨u,v,ev,nonzero p,one,two⟩

open Crypto.RISCV64.SailPort

example {base} (c : SailCall base) (env : c.Environment) (trace out)
    (run : specification.scheduled c env trace out) :
    ∃ final, SailPath base env.schedule 0 c.machine c.cpu trace final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final := run.2.1

end RISCV64

end Crypto.Secp256k1.Sign
