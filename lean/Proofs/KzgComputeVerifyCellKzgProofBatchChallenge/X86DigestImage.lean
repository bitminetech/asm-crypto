import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestSend
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HashBridge
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HashAdmission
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

open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.X86_64.Image}

structure DigestImage (r : Runtime base b q fixed adx auth) (image : Crypto.Kzg.CellChallenge.X86_64.Image) : Prop where
  align : (CallSite.hash.target base).toNat % 16 = 0
  target : canonical (CallSite.hash.target base + 64#64) = true
  text : Crypto.X86_64.Linked.CodeAuthority prefixBytes (CallSite.hash.target base) auth
  rom : ∀ u, Unaltered fixed r.start u → loaded prefixBytes (CallSite.hash.target base) u
  facts : ∀ u, Unaltered fixed r.start u →
    HashEntry.ImageFacts image (CallSite.hash.target base) auth u
  immutable : ∀ u : Cpu, u.regs.get .rsi = (b.work q.m q.n).base →
    ∀ region ∈ entryRegions image (CallSite.hash.target base) u, region = b.workHead q.m ∨ fixed region ∨ region = returnSlot u

namespace DigestArgs.Sent

theorem direction (h : Sent r entries tick x y v) (df : x.cpu.flags.df = false) :
    y.cpu.flags.df = false := by
  have eq := h.held.platform
  simp only [platformState,Prod.mk.injEq] at eq
  exact eq.2.2.2.2.2.trans df

variable (df : x.cpu.flags.df = false)
include df in
theorem admitted (a : Sent r entries tick x y v) (m : DigestImage r image) :
    HashEntry b q entries (CallSite.hash.target base) auth y.cpu := by
  have same := a.incoming.carried.image
  exact a.launch.digest r.entry a.pending.input m.align (r.image.link _)
    (a.launch.live.symm.trans a.incoming.live) (a.direction df) m.target (m.rom _ same) m.text r.rights

theorem nested_frame (a : Sent r entries tick x y v) (m : DigestImage r image) :
    Nested b q (stack r.start) fixed (Crypto.Kzg.CellChallenge.X86_64.frame y.cpu) (entryRegions image (CallSite.hash.target base) y.cpu) := by
  have ch := a.launch.frame
  have room : 568 ≤ (y.cpu.regs.get .rsp).toNat := (by decide : 568 ≤ 2568).trans ch.room
  refine ⟨stackRegion_valid _ 568 room,?_,ch.inside 568 (by decide),?_⟩
  · have align := ch.align
    have endAt := frame_base_end _ 568 room
    change (y.cpu.regs.get .rsp - BitVec.ofNat 64 568).toNat % 8 = 0
    omega
  · have pos := a.launch.second.trans a.pending.input.scratchPtr
    intro region hit
    rcases m.immutable _ pos region hit with work|code|slot
    · exact .inl work
    · exact .inr (.inl code)
    · subst region
      exact .inr (.inr ⟨ch.link,ch.held,ch.below 568 (by decide)⟩)

noncomputable def ready (a : Sent r entries tick x y v) (m : DigestImage r image)
    (direction : x.cpu.flags.df = false) : Enough image (CallSite.hash.target base) := by
  have same := a.incoming.carried.image
  have h := a.admitted direction m
  exact h.enough (a.nested_frame m) r.entry.regions (m.facts _ same)
    r.rights.read r.rights.write

#print axioms nested_frame
#print axioms ready
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
