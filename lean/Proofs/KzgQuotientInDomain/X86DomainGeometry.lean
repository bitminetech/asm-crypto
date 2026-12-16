import Proofs.KzgQuotientInDomain.X86Dispatch
import Proofs.KzgQuotientInDomain.X86DomainSerial
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)


open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.X86_64 (called)

variable {c d : Context} {s t u v : Cpu}

open Crypto.Kzg.Domain.Qualified.X86_64 (frame table scope fixedRegions)
open Crypto.HMACSHA256 (stackRegion regionSlice)

def Context.profile (c : Context) : Crypto.Kzg.Domain.Qualified.X86_64.Profile := if c.adx then .sha else .baseline
def Context.regions (c : Context) := (fixedRegions c.profile c.domain c.entry).tail

theorem Dispatched.fixed (h : Dispatched c s) :
    fixedRegions c.profile c.domain s = linkSlot c.entry :: c.regions := by
  rw [link_eq]
  unfold fixedRegions Crypto.Kzg.Domain.Qualified.X86_64.incoming
  rw [h.stack]
  rfl

def Context.imageCell (c : Context) (p : Address) := ∃ r ∈ c.regions, r.Contains p

theorem Dispatched.table_eq (h : Dispatched c s) : table s = c.req.roots := by
  unfold table
  rw [h.first]
  simp only [Request.roots,Request.scratch,regionSlice,RootsOfUnity.outputRegion,BitVec.add_zero]

theorem Dispatched.frame_eq (h : Dispatched c s) : frame s = c.frame.part 0 392 := by
  unfold frame
  rw [h.stack]

  unfold Stack.part Stack.area Stack.bytes Stack.low stackRegion regionSlice Context.frame layoutAt
  congr 1
  bv_omega

theorem Dispatched.frame_in (h : Dispatched c s) :
    ∀ p, (frame s).Contains p → c.frame.area.Contains p := by
  rw [h.frame_eq]
  exact h.active.ready.layout.good.inside 0 392 (by change 0 + 392 ≤ 520;decide)

theorem Dispatched.frame_child (h : Dispatched c s) :
    ∀ p, (frame s).Contains p → c.frame.callee.Contains p := by
  rw [h.frame_eq]
  exact h.active.ready.layout.good.subset 0 392 0 400 (by decide) (by decide)
    (by change 0 + 400 ≤ 520;decide)

theorem Dispatched.table_in (h : Dispatched c s) :
    ∀ p, (table s).Contains p → c.req.writable p := by
  rw [h.table_eq]
  exact fun p hp => .inl (h.active.ready.layout.valid.rootPart p hp)

theorem Dispatched.apart (h : Dispatched c s) : (frame s).Disjoint (table s) :=
  fun p hit => h.active.ready.layout.apart p (.inr (h.table_in p hit.2)) (h.frame_in p hit.1)

theorem Dispatched.space (h : Dispatched c s) :
    392 ≤ (s.regs.get .rsp).toNat ∧ (s.regs.get .rsp).toNat % 16 = 8 := by
  rw [h.stack]
  have space := h.active.ready.layout.good.room
  have align := h.active.ready.layout.stack
  change 520 ≤ (c.entry.regs.get .rsp).toNat at space
  simp only [Context.frame,layoutAt,Stack.low,BitVec.toNat_sub,BitVec.toNat_ofNat] at align ⊢
  omega

end Crypto.Kzg.QuotientInDomain.X86_64
