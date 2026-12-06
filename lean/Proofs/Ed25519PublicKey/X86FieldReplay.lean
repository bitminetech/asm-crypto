import Proofs.Ed25519PublicKey.X86PointCalls
import Proofs.X25519Add.X86Path
import Proofs.Curve25519Sub.X86Path
import Proofs.X25519Mul.X86Native

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Ed25519.PublicKey.RISCV64 (FieldOperation)
open Crypto.X25519.Mul.X86_64 (SpanOutside stackBase)
open Crypto.Poly1305.X86_64 (CodeAuthority)

def fieldImage : FieldOperation → List (Array UInt8)
  | .add => Ed25519PublicKeyImage.X86_64.fe_add
  | .sub => Ed25519PublicKeyImage.X86_64.fe_sub
  | .mul => Ed25519PublicKeyImage.X86_64.fe_mul

def fieldOperations : FieldOperation → List Instr
  | .add => Crypto.X25519.Add.X86_64.program
  | .sub => Crypto.Curve25519Sub.X86_64.program
  | .mul => Crypto.X25519.Mul.X86_64.program

def fieldLoaded : FieldOperation → Val → Cpu → Prop
  | .add => Crypto.X25519.Add.X86_64.loaded (fieldImage .add)
  | .sub => Crypto.X25519.Add.X86_64.loaded (fieldImage .sub)
  | .mul => Crypto.Poly1305.X86_64.loaded (fieldImage .mul)

def FieldPath (op : FieldOperation) (base : Val) (authority : Authority) (s out : Cpu) : Prop :=
  match op with
  | .add => ∃ ev, Crypto.X25519.Add.X86_64.Replay (fieldImage .add) base authority s (fieldOperations .add) ev out
  | .sub => ∃ ev, Crypto.X25519.Add.X86_64.Replay (fieldImage .sub) base authority s (fieldOperations .sub) ev out
  | .mul => ∃ ev, Crypto.Poly1305.X86_64.Replay (fieldImage .mul) base authority s (fieldOperations .mul) ev out

structure MulAccess (s : Cpu) (base : Val) (authority : Authority) : Prop where
  code : CodeAuthority (fieldImage .mul) base authority
  data : Crypto.X25519.Mul.X86_64.Grants authority s
  left : SpanOutside (s.regs.get .rsi) (stackBase s)
  right : SpanOutside (s.regs.get .rdx) (stackBase s)
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  separate : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat

structure FieldPlacement (op : FieldOperation) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  entry : s.rip = base
  live : s.ms = none
  code : fieldLoaded op base s
  wx : ∀ p, authority.executable p → ¬authority.writable p
  add : op = .add → Crypto.X25519.Add.X86_64.Grants base authority s
  sub : op = .sub → Crypto.Curve25519Sub.X86_64.Grants base authority s
  mul : op = .mul → MulAccess s base authority

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem field_replays (op : FieldOperation) (base : Val) (authority : Authority) (s : Cpu)
    (place : FieldPlacement op base authority s) : FieldPath op base authority s (execute (fieldOperations op) s) := by
  cases op
  · show ∃ ev, Crypto.X25519.Add.X86_64.Replay (fieldImage .add) base authority s (fieldOperations .add) ev _
    rw [show fieldImage .add = _ from fieldImages_checked.1]
    have loaded : Crypto.X25519.Add.X86_64.loaded (fieldImage .add) base s := place.code
    rw [show fieldImage .add = _ from fieldImages_checked.1] at loaded
    exact Crypto.X25519.Add.X86_64.path place.entry loaded place.live (place.add rfl) place.wx
  · show ∃ ev, Crypto.X25519.Add.X86_64.Replay (fieldImage .sub) base authority s (fieldOperations .sub) ev _
    rw [show fieldImage .sub = _ from fieldImages_checked.2.1]
    have loaded : Crypto.X25519.Add.X86_64.loaded (fieldImage .sub) base s := place.code
    rw [show fieldImage .sub = _ from fieldImages_checked.2.1] at loaded
    exact Crypto.Curve25519Sub.X86_64.path place.entry loaded place.live (place.sub rfl) place.wx
  · show ∃ ev, Crypto.Poly1305.X86_64.Replay (fieldImage .mul) base authority s (fieldOperations .mul) ev _
    rw [show fieldImage .mul = _ from fieldImages_checked.2.2.1]
    have loaded : Crypto.Poly1305.X86_64.loaded (fieldImage .mul) base s := place.code
    have access := place.mul rfl
    have code := access.code
    rw [show fieldImage .mul = _ from fieldImages_checked.2.2.1] at loaded code
    exact Crypto.X25519.Mul.X86_64.native_trace s place.entry place.live loaded code access.data
      access.left access.right access.link access.separate

end Crypto.Ed25519.PublicKey.X86_64
