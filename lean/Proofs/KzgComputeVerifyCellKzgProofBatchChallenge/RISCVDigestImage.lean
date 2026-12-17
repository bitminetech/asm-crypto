import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestSend
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHashBridge
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHashAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.RISCV64.Image}

structure DigestImage (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.RISCV64.Image) : Prop where
  align : (CallSite.hash.target base).toNat % 8 = 0
  rom : ∀ u, Unaltered fixed r.start u →
    Crypto.Poly1305.RISCV64.loaded prefixBytes (CallSite.hash.target base) u
  placement : ∀ u, Unaltered fixed r.start u →
    ChunkCodePlacement prefixBytes (CallSite.hash.target base) u.mem
  facts : ∀ u, Unaltered fixed r.start u → ∀ (es : Array CellChallenge.Entry) (h : HashEntry b q es (CallSite.hash.target base) u),
    HashEntry.ImageFacts image (CallSite.hash.target base) (h.clip image)
  fetchSha : ∀ u, Unaltered fixed r.start u →
    u.mem.canExec (shaBase image (CallSite.hash.target base + 64#64)) (Crypto.RISCV64.codeEnd + 2) = true
  immutable : ∀ u : CPU, u.reg 11#5 = (b.work q.m q.n).base →
    ∀ region ∈ codeRegions image ((CallSite.hash.target base) + 64#64) (work u), region = b.workHead q.m ∨ fixed region

namespace DigestArgs.Sent

theorem admitted (a : Sent r entries tick x y v) (m : DigestImage r image) :
    HashEntry b q entries (CallSite.hash.target base) y.cpu := by
  have same := a.incoming.carried.image
  exact a.launch.digest r.entry a.pending.input m.align (r.image.link _)
    (m.rom _ same) (m.placement _ same) (a.incoming.rights r.initial)

theorem nested_frame (a : Sent r entries tick x y v) (m : DigestImage r image) :
    Nested b q (stack r.start) fixed (Crypto.Kzg.CellChallenge.RISCV64.frame y.cpu) (codeRegions image ((CallSite.hash.target base) + 64#64) (work y.cpu)) := by
  have ch := a.launch.frame
  have room : 592 ≤ (y.cpu.reg 2#5).toNat := (by decide : 592 ≤ 2880).trans ch.room
  refine ⟨stackRegion_valid _ 592 room,?_,ch.inside 592 (by decide),?_⟩
  · have align := ch.align
    have endAt := frame_base_end _ 592 room
    change (y.cpu.reg 2#5 - BitVec.ofNat 64 592).toNat % 8 = 0
    omega
  · have pos := a.launch.second.trans a.pending.input.scratchPtr
    exact fun region hit => Or.imp_right Or.inl (m.immutable _ pos region hit)

noncomputable def ready (a : Sent r entries tick x y v) (m : DigestImage r image)
    : Enough image (CallSite.hash.target base) := by
  have same := a.incoming.carried.image
  have h := a.admitted m
  exact h.enough (a.nested_frame m) r.entry.regions (m.facts _ same _ h)
    (a.incoming.rights r.initial).read (a.incoming.rights r.initial).write r.ram

#print axioms nested_frame
#print axioms ready
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
