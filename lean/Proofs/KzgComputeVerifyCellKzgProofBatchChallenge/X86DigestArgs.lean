import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Route
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HashArguments
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

structure DigestArgs (base : Address) (b : Buffers) (q : Request)
    (entries : Array CellChallenge.Entry) (s : Cpu) : Prop where
  input : Transcript.Loaded b q entries (byteView s.mem) (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx)
  pc : AtCall base .hash s
  dest : s.regs.get .r15 = b.request.base

theorem Coupled.digestArgs (c : Coupled (ownership b stk fixed) s u)
    (a : DigestArgs base b q entries s) : DigestArgs base b q entries u := by
  refine ⟨?_,c.pc.trans a.pc,(c.regs _).trans a.dest⟩
  obtain ⟨_,_,sub⟩ := a.input.ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  simp only [c.regs]
  exact a.input.transport (c.stable a.input.ready)
    (fun p hit => c.cell p (.inr (.inr (.inl (sub p hit)))))

theorem HeldFrame.sizeWord (a : EntryData s b q fixed) (ready : b.Ready q)
    (effect : (byteView v.mem) = b.sized q (byteView u.mem))
    (platform : platformState v = platformState u) : HeldFrame s b u v := by
  obtain ⟨valid,_,sub⟩ := ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  refine ⟨?_,?_,platform⟩
  · rw [effect]
    exact write_away _ _ _ valid fun p hit =>
      a.regions.stackStorage p ⟨a.spill_inside p hit.2,sub p hit.1⟩
  · rw [effect]
    exact write_away _ _ _ valid fun p hit => ready.separate p ⟨sub p hit.1,hit.2⟩

namespace DigestArgs

theorem serial (a : EntryData s b q fixed) (h : Working u b q q.m)
    (tr : Transcript b q entries) (pos : Located base .hashArgs u)
    (count : u.regs.get .rax = BitVec.ofNat 64 q.n)
    (platform : platformState (Block.hashArgs.eval u) = platformState u)
    : let v := Block.hashArgs.eval u
      DigestArgs base b q entries v ∧ v.regs.get .rsp = u.regs.get .rsp ∧ HeldFrame s b u v := by
  have header := h.table.complete
  obtain ⟨pc,level,_,effect⟩ := hash_arguments u b q h.live h.dest h.m count
  have saved := (hashArgs_effect u h.live).saved .r15 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  refine ⟨⟨tr.load effect h.payload header,?_,saved.trans h.dest⟩,level,
    HeldFrame.sizeWord a h.ready effect.memory platform⟩
  · apply pc.trans
    unfold Located at pos
    rw [pos,BitVec.add_assoc]
    rfl

#print axioms serial
#print axioms Coupled.digestArgs
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
