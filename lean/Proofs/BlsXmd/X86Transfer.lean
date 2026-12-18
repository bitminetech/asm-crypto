import Proofs.BlsXmd.X86Plan

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)


variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.BlsXmd.ARM64 (Holds Writes)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.Kzg.Challenge.X86_64 (move_q lea_q store_imm_q store_reg_q move_imm_d)
open Crypto.X86_64 (dataAccesses operandAccess byteView_write64 byteView_write)
open Crypto.BlsXmd.ARM64 (headerMem encoded_packet header_frame)

open Crypto.BlsXmd.ARM64 (Same part_mem part_byte)

open Crypto.BlsXmd.ARM64 (read_slice addr_ne)
open Crypto.HMACSHA256.X86_64 (copyEvents copySteps)

variable {p : Plan c} {q : Plan d} {i k n : Nat}

open Crypto.ARM64.Imported (address_reconstruct)

theorem CopyResult.frameBytes (h : CopyResult n s t) :
    Writes (byteView s.mem) (byteView t.mem) (s.regs.get .rdi) n := by
  have perm (f : Option Arm64.Perm → Bool) (q : Val) (k : Nat) :
      (byteView t.mem).allPerm f q k = (byteView s.mem).allPerm f q k := by
    induction k generalizing q with
    | zero => rfl
    | succ k ih => rw [Arm64.Memory.allPerm,Arm64.Memory.allPerm,ih];rfl
  have lazyEq (q : Val) (k : Nat) :
      (byteView t.mem).allNoLazyFree q k = (byteView s.mem).allNoLazyFree q k := by
    induction k generalizing q with
    | zero => rfl
    | succ k ih => rw [Arm64.Memory.allNoLazyFree,Arm64.Memory.allNoLazyFree,ih];rfl
  refine ⟨?_,fun _ _ => perm _ _ _,fun _ => rfl,?_⟩
  · intro q k h
    rwa [Arm64.Memory.canRead,perm,lazyEq]
  intro q away
  apply view_cell
  apply h.frame
  by_contra! lt
  exact away _ lt (address_reconstruct _ _).symm

theorem CopyResult.data (h : CopyResult a.size s t) (src : Holds (byteView s.mem) (s.regs.get .rsi) a) :
    Holds (byteView t.mem) (s.regs.get .rdi) a := fun i => (h.bytes i i.isLt).trans (src i)

theorem Stable.copy (h : Stable p s) (copy : CopyResult n s t) : Stable p t := by
  refine ⟨(copy.other _ (by decide) (by decide) (by decide)).trans h.stack,
    (copy.other _ (by decide) (by decide) (by decide)).trans h.len,
    (copy.other _ (by decide) (by decide) (by decide)).trans h.work,
    (copy.other _ (by decide) (by decide) (by decide)).trans h.output,?_⟩
  rw [copy.flags,h.direction]

theorem Tagged.copy (h : Tagged p s) (copy : CopyResult n s t) : Tagged p t :=
  (copy.other .rbp (by decide) (by decide) (by decide)).trans h

theorem copy_length (pc src dst : Val) (n : Nat) : (copyEvents pc src dst n).length = n+1 := by
  simp [copyEvents]

abbrev CopyAt (image : Image) (off : Nat) :=
  Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) off = some copyByte

theorem move_bytes (ready : Loaded c s) (parsed : CopyAt c.image off) (small : off < 2^64)
    (pc : s.rip = addr c.base off) (live : s.ms = none) (df : s.flags.df = false)
    {src dst : Region} (r : src.Valid) (w : dst.Valid)
    (read : ∀ q, src.Contains q → c.sc.protected q)
    (write : ∀ q, dst.Contains q → c.sc.exclusive q)
    (si : s.regs.get .rsi = addr src.base i) (di : s.regs.get .rdi = addr dst.base k)
    (cx : s.regs.get .rcx = BitVec.ofNat 64 n)
    (fits : i+n ≤ src.bytes) (room : k+n ≤ dst.bytes) (bound : n < 2^64)
    (disjoint : (regionSlice src i n).Disjoint (regionSlice dst k n)) :
    ∃ t, Path c s (copyEvents (addr c.base off) (addr src.base i) (addr dst.base k) n) t ∧
      CopyResult n s t ∧ Writes (byteView s.mem) (byteView t.mem) (addr dst.base k) n := by
  have separate : ∀ j < n, n ≤ (s.regs.get .rsi + BitVec.ofNat 64 j - s.regs.get .rdi).toNat := by
    rw [si,di]
    intro j hj
    exact caller_outside_delta _ (regionSlice_valid _ _ _ w room) _
      (fun h => disjoint _ ⟨part_byte r i n fits j hj,h⟩)
  have result := copy_result n s live bound df cx separate
  refine ⟨_,?_,result,di ▸ result.frameBytes⟩
  have entry := ready.worker
  have code := fetch_grant entry.text parsed (s := s) pc
  have run := copy_fetched s parsed small bound pc entry.text entry.code code live df cx separate
    (by
      rw [si]
      intro j hj
      have h := read _ (part_mem r i n fits j hj)
      exact ⟨c.canonicalData _ h,c.readable _ h⟩)
    (by
      rw [di]
      intro j hj
      have h := write _ (part_mem w k n room j hj)
      exact ⟨c.canonicalData _ (.inr h),c.writable _ h⟩)
  rw [pc,si,di] at run
  exact .scalar entry run

theorem disjoint_slices {r w : Region} {j : Nat} (vr : r.Valid) (vw : w.Valid)
    (fit : i+n ≤ r.bytes) (room : j+n ≤ w.bytes) (apart : r.Disjoint w) :
    (regionSlice r i n).Disjoint (regionSlice w j n) :=
  fun q hit => apart q ⟨regionSlice_inside _ _ _ vr fit _ hit.1,regionSlice_inside _ _ _ vw room _ hit.2⟩

theorem copy_inside (ready : Loaded c s) (parsed : CopyAt c.image off) (small : off < 2^64)
    (pc : s.rip = addr c.base off) (live : s.ms = none) (h : Stable p s)
    (si : s.regs.get .rsi = addr p.work.base i) (di : s.regs.get .rdi = addr p.work.base k)
    (cx : s.regs.get .rcx = BitVec.ofNat 64 n)
    (order : i+n ≤ k) (room : k+n ≤ p.work.bytes) (bound : n < 2^64) :
    ∃ t, Path c s (copyEvents (addr c.base off) (addr p.work.base i) (addr p.work.base k) n) t ∧
      CopyResult n s t ∧ Writes (byteView s.mem) (byteView t.mem) (addr p.work.base k) n :=
  move_bytes ready parsed small pc live h.direction p.window.valid p.window.valid
    (fun q hit => .inr (p.window.workHeld _ hit)) p.window.workHeld si di cx (by omega) room bound
    (regionSlices_disjoint _ _ _ _ _ p.window.valid order room)

#print axioms CopyResult.frameBytes
#print axioms CopyResult.data
#print axioms Stable.copy
#print axioms Tagged.copy
#print axioms copy_length
#print axioms move_bytes
#print axioms disjoint_slices
#print axioms copy_inside

end Crypto.BlsXmd.X86_64
