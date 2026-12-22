import Proofs.Secp256k1Verify.RISCVScalarEntry

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU Access Width)
open Crypto.RISCV64.Linked (Images Replay)

theorem linked_window {Image : Type} {images : Images Image} {s t : CPU} {events sp depth}
    (path : Replay images s events t) (w : NativeWindow s.mem sp depth) :
    NativeWindow t.mem sp depth := by
  refine ⟨w.toSpace,?_,?_⟩
  · intro p inside
    have a : (Access.read p .byte).permitted s.mem = true := by
      simpa [Access.permitted,Width.bytes,Nat.mod_one] using w.input p inside
    simpa [Access.permitted,Width.bytes,Nat.mod_one] using path.keeps_access _ a
  · intro p inside
    have a : (Access.write p .byte).permitted s.mem = true := by
      simpa [Access.permitted,Width.bytes,Nat.mod_one] using w.output p inside
    simpa [Access.permitted,Width.bytes,Nat.mod_one] using path.keeps_access _ a

end Crypto.Secp256k1.Verify.RISCV64
