import Proofs.AES128GHASH.RISCV64.AllSites
import Proofs.AES128GHASH.RISCV64.PlacedPath
import Proofs.AES128GHASH.RISCV64.MemoryFragment
import Models.RISCV64SailWindow
import Proofs.HMACSHA256.RISCV64Scheduling

namespace AES128GHASH.RV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes)

theorem GhashOp.fetch_member (op : GhashOp) (cpu : CPU) :
    Access.fetch cpu.pc op.width ∈ op.accesses cpu := by
  rw [op.fetch_head cpu]
  exact List.mem_cons_self

theorem operand_window {scope : BorrowScope} {a : Access}
    (borrowed : CallAccess scope (Crypto.RISCV64.memoryEvent a))
    (ram : ∀ p, scope.protected p → RAMWindow p 1) (kind : a.isData = true) :
    RAMWindow a.span.1 a.span.2 := by
  have within := Crypto.HMACSHA256.RISCV64.within_scope borrowed
  cases a with
  | fetch => cases kind
  | read | write =>
    apply RAMWindow.of_bytes
    exact fun i hi => ram _ (within i hi)

private theorem image_is_ordinary :
    imageBytes.all (fun bytes => ((decodeGhash bytes).map GhashOp.ordinary).getD false) = true := by
  decide +kernel

theorem linked_site_ordinary {off : Nat} {op : GhashOp}
    (site : DecodedBytes decodeGhash GhashOp.width imageBytes 0 off op) :
    op.ordinary = true := by
  let before := site.before
  let bytes := site.bytes
  let after := site.after
  have partition : imageBytes = before ++ bytes :: after := site.partition
  have member : bytes ∈ imageBytes := by rw [partition]; simp
  have ordinary := List.all_eq_true.mp image_is_ordinary bytes member
  have decode : decodeGhash bytes = some op := site.decoded
  simpa only [decode, Option.map_some, Option.getD_some] using ordinary

theorem fetch_site {base : Addr} {s : CPU} {op : GhashOp}
    (code : loaded base s) (fetched : fetch base s = some op) :
    ∃ off, s.pc = base + BitVec.ofNat 64 off ∧
      Nonempty (DecodedBytes decodeGhash GhashOp.width imageBytes 0 off op) := by
  let off := (s.pc - base).toNat
  have pc : s.pc = base + BitVec.ofNat 64 off :=
    (Crypto.ARM64.Imported.address_reconstruct base s.pc).symm
  have within : off < 2 ^ 64 := (s.pc - base).isLt
  have lookup : (decodeAt off).bind (fun expected =>
      decodeGhash (Crypto.Keccak256.fetchBytes (fun p => UInt8.ofBitVec (s.mem.read8 p)) s.pc
        expected.width)) = some op := fetched
  obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp lookup
  have same := Option.some.inj ((fetch_loaded code pc within parsed).symm.trans fetched)
  subst expected
  exact ⟨off, pc, declared_site parsed⟩

theorem placed_step_of_fetch {base : Addr} {s out : CPU} {op : GhashOp}
    {ops : List GhashOp} {events : List (List Access)} {scope : BorrowScope}
    (code : loaded base s)
    (placement : ChunkCodePlacement imageBytes base s.mem)
    (fetched : fetch base s = some op)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (scopeRam : ∀ p, scope.protected p → RAMWindow p 1)
    (borrowed : ∀ a ∈ op.accesses s, CallAccess scope (Crypto.RISCV64.memoryEvent a))
    (later : PlacedPath base (op.step s) ops events out) :
    PlacedPath base s (op :: ops) (op.accesses s :: events) out := by
  obtain ⟨off, pc, ⟨site⟩⟩ := fetch_site code fetched
  have executable := List.all_eq_true.mp allowed _ (op.fetch_member s)
  have operands : OperandMemory s (op.accesses s) :=
    ⟨allowed, fun a member data => operand_window (borrowed a member) scopeRam data⟩
  exact .step code placement pc site (linked_site_decode site)
    (linked_site_ordinary site) executable operands later

#print axioms placed_step_of_fetch
end AES128GHASH.RV64
