import Proofs.Ed25519PublicKey.X86CallerScope
import Proofs.Ed25519PublicKey.X86PublicPointAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.X25519.Mul.X86_64 (SpanOutside)

theorem x86StackLength (windows : Bool) (s : Cpu) :
    (stackAllocation (x86Profile windows) (s.regs.get .rsp)).bytes = 1416 := by cases windows <;> rfl

theorem x86StackFloor (windows : Bool) (s : Cpu) :
    (stackAllocation (x86Profile windows) (s.regs.get .rsp)).base = rootPointStackFloor s := by cases windows <;> rfl

theorem x86LiteralReadonly {windows base auth} {s : Cpu}
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (pool : LinkedLiteral) (j : Nat) (fit : j < (literalRegion (x86Profile windows) base pool).bytes) :
    ¬ auth.writable ((literalRegion (x86Profile windows) base pool).base + BitVec.ofNat 64 j) := by
  let p := (literalRegion (x86Profile windows) base pool).base + BitVec.ofNat 64 j
  have held : (publicKeyScope windows base s).shared p := Or.inr (Or.inl
    ⟨pool, caller_region_contains_offset _ (geometry.literalExtent pool) j fit⟩)
  exact fun w => geometry.separates p held (rights.write p w)

end Crypto.Ed25519.PublicKey.X86_64
