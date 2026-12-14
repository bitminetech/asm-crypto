import Proofs.Secp256k1ModPow.RISCVChildResult
import Proofs.Secp256k1ModPow.RISCVDecode
import Proofs.Ed25519ScalarMul.RISCV64Sail
import Proofs.Ed25519ScalarMul.RISCV64Grants
import Proofs.RISCV64.LinkedExecution

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)
open Crypto.Keccak256 (instructionAt byteLength decodeSequence)

inductive Image where
  | power | multiply

def liftProduct (op : Crypto.Poly1305.RISCV64.Op) : Op := .core (.core op)

def imagesAt (base : Addr) : Images Image where
  bytes
    | .power => instructions
    | .multiply => Crypto.Ed25519.ScalarMulImage.RISCV64.instructions
  address
    | .power => base
    | .multiply => base + BitVec.ofNat 64 multiplierOffset
  decoder
    | .power => decodeChunk
    | .multiply => fun chunk => (Crypto.Poly1305.RISCV64.decodeChunk chunk).map liftProduct

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 20000 in
private theorem child_decoding (base : Addr) :
    decodeSequence ((imagesAt base).decoder .multiply) Op.width
      (byteLength Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) 0 Crypto.Ed25519.ScalarMulImage.RISCV64.instructions =
    (Crypto.Poly1305.RISCV64.decoded Crypto.Ed25519.ScalarMulImage.RISCV64.instructions).map
      (List.map (fun (entry : Nat × Crypto.Poly1305.RISCV64.Op) => (entry.1, liftProduct entry.2))) := by
  change decodeSequence (fun chunk => (Crypto.Poly1305.RISCV64.decodeChunk chunk).map liftProduct) Op.width
      (byteLength Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) 0 Crypto.Ed25519.ScalarMulImage.RISCV64.instructions = _
  decide +kernel

set_option maxRecDepth 12000 in
private theorem child_decode {base : Addr} {off : Nat} {op : Crypto.Poly1305.RISCV64.Op}
    (parsed : Crypto.Poly1305.RISCV64.decodeAt Crypto.Ed25519.ScalarMulImage.RISCV64.instructions off = some op) :
    (imagesAt base).decode .multiply off = some (liftProduct op) := by
  unfold Crypto.Poly1305.RISCV64.decodeAt instructionAt at parsed
  obtain ⟨ops, scanned, selected⟩ := Option.bind_eq_some_iff.mp parsed
  unfold Images.decode instructionAt
  change (decodeSequence ((imagesAt base).decoder .multiply) Op.width
    (byteLength Crypto.Ed25519.ScalarMulImage.RISCV64.instructions) 0 Crypto.Ed25519.ScalarMulImage.RISCV64.instructions).bind _ = _
  rw [child_decoding, scanned]
  change ((ops.map (fun item => (item.1, liftProduct item.2))).find? (fun entry => entry.1 == off)).bind _ = _
  obtain ⟨item, found, result⟩ := Option.bind_eq_some_iff.mp selected
  have passed : (ops.map (fun item => (item.1, liftProduct item.2))).find? (fun entry => entry.1 == off) =
      some (item.1, liftProduct item.2) := by
    rw [List.find?_map]
    exact congrArg (Option.map (fun item : Nat × Crypto.Poly1305.RISCV64.Op => (item.1, liftProduct item.2))) found
  rw [passed]
  exact congrArg (fun q => some (liftProduct q)) (Option.some.inj result)

set_option maxRecDepth 16000 in
theorem lift_product {base : Addr} {s t : CPU} {events : List (List Access)}
    {ops : List Crypto.Poly1305.RISCV64.Op} (code : Loaded (imagesAt base) s.mem)
    (path : Crypto.Poly1305.RISCV64.Replay Crypto.Ed25519.ScalarMulImage.RISCV64.instructions
      (base + BitVec.ofNat 64 multiplierOffset) s ops events t) :
    Replay (imagesAt base) s events t := by
  induction path with
  | nil => exact .nil _
  | @step s out op ops events fetched grants _ ih =>
    let addr := (imagesAt base).address .multiply
    let off := (s.pc - addr).toNat
    have pos : s.pc = addr + BitVec.ofNat 64 off := (Crypto.ARM64.Imported.address_reconstruct _ _).symm
    have fits : off < 2 ^ 64 := (s.pc - addr).isLt
    have parsed : Crypto.Poly1305.RISCV64.decodeAt Crypto.Ed25519.ScalarMulImage.RISCV64.instructions off = some op := by
      cases h : Crypto.Poly1305.RISCV64.decodeAt Crypto.Ed25519.ScalarMulImage.RISCV64.instructions off with
      | none =>
        change (Crypto.Poly1305.RISCV64.decodeAt Crypto.Ed25519.ScalarMulImage.RISCV64.instructions off).bind _ = some op at fetched
        rw [h] at fetched
        cases fetched
      | some expected =>
        have earlier := Crypto.Poly1305.RISCV64.fetch_loaded (code.bytes .multiply) pos fits h
        exact earlier.symm.trans fetched
    have actual := Images.fetch_loaded code pos fits (child_decode parsed)
    exact .step actual grants (ih (code.after_step (op := liftProduct op) grants))

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem entry_checked {base : Addr} : checkFragment (imagesAt base) .power 0 enter = true := by
  change checkFragment (imagesAt 0) .power 0 enter = true
  decide +kernel
theorem copy_checked {base : Addr} : checkFragment (imagesAt base) .power 98 saveSquare = true := by
  change checkFragment (imagesAt 0) .power 98 saveSquare = true
  decide +kernel
theorem gate_checked {base : Addr} : checkFragment (imagesAt base) .power 114 (examineBit ++ [skip]) = true := by
  change checkFragment (imagesAt 0) .power 114 (examineBit ++ [skip]) = true
  decide +kernel
theorem latch_checked {base : Addr} : checkFragment (imagesAt base) .power 150 latch = true := by
  change checkFragment (imagesAt 0) .power 150 latch = true
  decide +kernel
theorem exit_checked {base : Addr} : checkFragment (imagesAt base) .power 156 leave = true := by
  change checkFragment (imagesAt 0) .power 156 leave = true
  decide +kernel

theorem ProductSite.prepare_checked {base : Addr} (site : ProductSite) :
    checkFragment (imagesAt base) .power site.offset (prepare site.isSquare ++ [site.instruction]) = true := by
  change checkFragment (imagesAt 0) .power site.offset (prepare site.isSquare ++ [site.instruction]) = true
  cases site <;> decide +kernel

def ProductSite.trace (site : ProductSite) (s : CPU) : List (List Access) :=
  observations (prepare site.isSquare ++ [site.instruction]) s ++
    Crypto.Poly1305.RISCV64.observations Crypto.Ed25519.ScalarMul.RISCV64.program (site.callee s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem ProductSite.linked (site : ProductSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (images : Loaded (imagesAt base) s.mem)
    (wrap : CodeGrants ((imagesAt base).bytes .power) ((imagesAt base).address .power) s)
    (mul : CodeGrants ((imagesAt base).bytes .multiply) ((imagesAt base).address .multiply) s)
    (childGrants : Crypto.P256.ModMul.RISCV64.CallGrants (Crypto.Ed25519.ScalarMul.RISCV64.reordered (site.callee s))) :
    Replay (imagesAt base) s (site.trace s) (site.out s) := by
  have setup (ops : List Op) (t : CPU) (noMem : ∀ op ∈ ops, ∀ now : CPU, (op.accesses now).drop 1 = []) :
      DataGrants ops t := by
    induction ops generalizing t with
    | nil => exact trivial
    | cons op tail ih =>
      have first := noMem op List.mem_cons_self t
      refine ⟨?_, ih _ (fun k seen now => noMem k (List.mem_cons_of_mem _ seen) now)⟩
      rw [first]
      rfl
  have data : DataGrants (prepare site.isSquare ++ [site.instruction]) s := by
    apply setup
    intro op present now
    cases site <;> simp [prepare, ProductSite.isSquare, ProductSite.instruction] at present
    all_goals rcases present with h | h | h | h | h <;> subst op <;> rfl
  have caller : Replay (imagesAt base) s (observations (prepare site.isSquare ++ [site.instruction]) s) (site.callee s) :=
    fragment_replay site.prepare_checked pc images wrap data
  have next := (site.enters s base pc).1
  have atChild : (site.callee s).pc = (imagesAt base).address .multiply + BitVec.ofNat 64 0 := by
    simpa [imagesAt] using next
  have still := caller.keeps_code images
  obtain ⟨events, body⟩ := Crypto.Poly1305.RISCV64.fragment_replay Crypto.Ed25519.ScalarMul.RISCV64.image_checked
    atChild (still.bytes .multiply) (caller.keeps_exec mul) (Crypto.Ed25519.ScalarMul.RISCV64.nativeGrants _ childGrants)
  have child := lift_product still body
  rw [body.observations_eq] at child
  exact caller.append child

end Crypto.Secp256k1.ModPow.RISCV64
