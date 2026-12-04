import Proofs.AES128GHASH.RISCV64.NativeSite
import Proofs.AES128GHASH.RISCV64.NativeMultiply

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes)

/-- A finite CPU path whose loaded instruction bytes and permitted RAM
    operands can be replayed by the Sail model. -/
inductive PlacedPath (base : Addr) : CPU → List GhashOp → List (List Access) → CPU → Prop where
  | nil (start : CPU) : PlacedPath base start [] [] start
  | step {start out : CPU} {op : GhashOp} {ops : List GhashOp} {events : List (List Access)}
      {off : Nat}
      (code : loaded base start)
      (placement : ChunkCodePlacement imageBytes base start.mem)
      (pc : start.pc = base + BitVec.ofNat 64 off)
      (site : DecodedBytes decodeGhash GhashOp.width imageBytes 0 off op)
      (certified : ∀ (m : RegisterMachine), DecodeProfile m → DecodeAtIndex m site.before.length)
      (ordinary : op.ordinary = true)
      (executable : (Access.fetch start.pc op.width).permitted start.mem = true)
      (operands : OperandMemory start (op.accesses start))
      (later : PlacedPath base (op.step start) ops events out) :
      PlacedPath base start (op :: ops) (op.accesses start :: events) out

theorem PlacedPath.append {base : Addr} {start middle out : CPU}
    {a b : List GhashOp} {front back : List (List Access)}
    (first : PlacedPath base start a front middle)
    (second : PlacedPath base middle b back out) :
    PlacedPath base start (a ++ b) (front ++ back) out := by
  induction first with
  | nil => exact second
  | step code placement pc site certified ordinary executable operands later ih =>
    exact .step code placement pc site certified ordinary executable operands (ih second)

theorem PlacedPath.sail {base : Addr} {start out : CPU} {ops : List GhashOp}
    {events : List (List Access)} (path : PlacedPath base start ops events out)
    {m : Machine} (board : ScalarBoard m) (agreement : StateAgrees m start) :
    ∃ final, NativeRegisterPath m start ops events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil => exact ⟨m, .nil m _, agreement, fun _ _ => rfl⟩
  | step code placement pc site certified ordinary executable operands later ih =>
    obtain ⟨ast, next, projected, retired, nextAgreement, stable⟩ :=
      native_site board agreement code placement pc site (certified m board.decode) ordinary executable operands
    obtain ⟨final, rest, finalAgreement, finalStable⟩ := ih (board.of_system stable) nextAgreement
    exact ⟨final, .cons projected retired rest, finalAgreement, stable.trans finalStable⟩

#print axioms PlacedPath.sail
end AES128GHASH.RV64
