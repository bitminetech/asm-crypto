import Proofs.BlsG2InSubgroup.RISCVWindows

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

variable {c : Resources base} {src other dst : Slot} {q r : EthLib.Cryptography.Bls.G2}

open Crypto.BlsG2Neg.RISCV64 (source destination scope)

theorem neg_included (h : Nested c s .neg) (x : source s = loc c.cpu src)
    (y : destination s = loc c.cpu dst) (w : dst ≠ .input) :
    Included (BlsG2Neg.RISCV64.scope (target c.cpu.pc .neg) s) (scopeAt c.cpu) := by
  have write (p : Addr) (e : (BlsG2Neg.RISCV64.scope (target c.cpu.pc .neg) s).exclusive p) :
      (scopeAt c.cpu).exclusive p := by
    rcases e with a|b
    · rw [y] at a; exact .inl (c.inStack dst w p (a))
    · exact .inl (h.inside p b)
  refine ⟨?_,write⟩
  rintro p ((code|pool|⟨a,_⟩)|e)
  · exact .inl (h.shared p (.inl code))
  · exact .inl (h.shared p (.inr pool))
  · rw [x] at a;exact c.held src p a
  · exact .inr (write p e)

def negResources (h : Nested c s .neg) (x : source s = loc c.cpu src)
    (y : destination s = loc c.cpu dst) (ne : src ≠ dst) (w : dst ≠ .input)
    (arg : Holds s.mem (loc c.cpu src) q) :
    BlsG2Neg.RISCV64.AmbientInvocation (target c.cpu.pc .neg) := by
  have sub := neg_included h x y w
  have tab : BlsG2Neg.RISCV64.CofactorTables (target c.cpu.pc .neg) s := h.tables
  exact {
    cpu := s
    pc := h.pc
    nativeImage := tab.nativeImage
    baseAligned := tab.baseAligned
    stackAligned := h.aligned
    stackRoom := h.available
    inputAligned := by rw [x];exact c.layout.aligned src
    outputAligned := by rw [y];exact c.layout.aligned dst
    returnAligned := h.link
    inputExtent := by rw [x];exact c.layout.valid src
    outputExtent := by rw [y];exact c.layout.valid dst
    frameExtent := h.valid
    imageExtent := tab.imageExtent
    poolExtent := tab.poolExtent
    point := by rw [x];exact BlsG2MulNegX.neg_input arg
    pool := tab.pool
    pointsDisjoint := by rw [x,y];exact c.layout.apart src dst ne
    frameSource := by rw [x];exact h.apart src
    frameDestination := by rw [y];exact h.apart dst
    separation := by
      intro p sh ex
      have a := c.separate p (sub.exclusiveAt p ex)
      rcases sh with code|pool|⟨u,v⟩
      · exact a (h.shared p (.inl code))
      · exact a (h.shared p (.inr pool))
      · rw [x] at u
        exact ex.elim v (fun f => h.apart src (by decide) p ⟨f,u⟩)
    nativeExecutable := tab.nativeExecutable
    readable := by
      rintro p (u|f|pool)
      · rw [x] at u;exact h.readSlot src p u
      · exact h.readStack p f
      · exact h.readPool p pool
    writable := fun p a => h.writable p (sub.exclusiveAt p a)
  }

#print axioms negResources
end Crypto.BlsG2InSubgroup.RISCV64
