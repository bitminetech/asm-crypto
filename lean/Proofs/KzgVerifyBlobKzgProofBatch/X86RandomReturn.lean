import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue
import Proofs.KzgCellChallenge.X86Dispatch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.NativeHash

open Crypto.Baseline (Region Address Authority)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.HMACSHA256.X86_64 (ShaResources establish_sha_entry)
open X86
open Crypto.X86_64 (Event NativeSerial SameContext byteView)
open Crypto.Kzg.CellChallenge.X86_64 (recordSHA)

open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Transcript (Writes digest)
open Crypto.Kzg.BatchImages.Workspace (blobData)

def stackArea (fast : Bool) (s : Cpu) : Region :=
  if fast then ⟨s.regs.get .rsp - 136#64,136⟩ else Crypto.X86_64.stackRegion s

structure Returned (fast : Bool) (s u : Cpu) : Prop where
  pc : u.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : u.regs.get .rsp = s.regs.get .rsp + 8#64
  live : u.ms = none
  work : u.regs.get .r14 = s.regs.get .r14
  frame : ∀ p, ¬(stackArea fast s).Contains p → ¬(Crypto.X86_64.outputRegion s).Contains p →
    (byteView u.mem).cells p = (byteView s.mem).cells p

variable {base : Address} {s u : Cpu} {m : ByteList} {l : Log}
  {r : Region} {n : Nat} {auth : Authority} {fast : Bool}

theorem Run.returns (h : Run base m auth fast s u l) : Returned fast s u := by
  cases h with
  | scalar slow ran =>
    subst fast
    refine ⟨ran.result.pc,ran.result.stack,ran.result.live,ran.result.saved 4,?_⟩
    exact fun p stack data => congrArg (fun b => some (none,b)) (ran.result.frame p data stack)
  | hardware quick ran =>
    subst fast
    refine ⟨ran.result.pc,ran.result.stack,?_,ran.result.saved _ (by unfold Crypto.X86_64.SHA.ShouldPreserve;decide),?_⟩
    · have alive := ran.result.live
      cases eq : u.ms with
      | none => rfl
      | some => simp [Cpu.stopped,eq] at alive
    · intro p stack data
      apply congrArg (fun b => some (none,b))
      apply ran.result.frame
      · exact Nat.le_trans (show 128 ≤ 136 by decide)
          (caller_outside_delta _ ran.entry.memory.frameValid p stack)
      · intro j hj eq
        exact data (eq.symm ▸ caller_region_contains_offset _ ran.entry.memory.digestValid j hj)

theorem Returned.writes (h : Returned fast s u)
    (ptr : s.regs.get .rsi = (digest r n).base)
    (sep : (stackArea fast s).Disjoint r) :
    Writes r (blobData n + (56 + 160*n)) 32 (byteView s.mem) (byteView u.mem) := by
  have eq : Crypto.X86_64.outputRegion s = digest r n :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ptr
  intro p hit out
  exact h.frame p (fun bad => sep p ⟨bad,hit⟩) (by rw [eq]; exact out)

#print axioms Run.returns
#print axioms Returned.writes
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.NativeHash
