import Proofs.BlsXmd.X86ClipPath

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

open Crypto.X86_64 (read64_write64)

def Plan.outputLog (p : Plan c) (i : Nat) :=
  copyEvents (addr c.base 513) (addr p.work.base 40)
    (addr p.uniform.base (24+written p.n i)) (Crypto.BlsXmd.amount p.n i)

structure Written (p : Plan c) (s : Cpu) (i : Nat) : Prop where
  stable : Stable p s
  tag : Tagged p s
  live : s.ms = none
  material : Material p (byteView s.mem)
  output : Published p (byteView s.mem) (i+1)
  active : i < rounds p.n
  counters : Counters p s i (i+1)
  digest : Holds (byteView s.mem) (addr p.work.base 40) (sha (p.pre i))

theorem amount_size (p : Plan c) (i : Nat) :
    ((sha (p.pre i)).extract 0 (Crypto.BlsXmd.amount p.n i)).size = Crypto.BlsXmd.amount p.n i := by
  rw [ByteArray.size_extract,hash_size]
  unfold amount
  omega

theorem Plan.output_room (p : Plan c) (i : Nat) :
    24+written p.n i+Crypto.BlsXmd.amount p.n i ≤ p.uniform.bytes := by
  rw [Nat.add_assoc,← copy_count]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left p.n _) 24) p.capacity

theorem OutputReady.commit (h : OutputReady p s i)
    (path : CopyResult (Crypto.BlsXmd.amount p.n i) s t) :
    Published p (byteView t.mem) (i+1) := by
  have w := path.frameBytes
  rw [h.dest] at w
  have fit := p.output_room i
  have lim : p.uniform.base.toNat+p.uniform.bytes ≤ 2^64 := p.valid
  have size := p.emitted_size i
  have saved (j : Nat) (hj : j ≤ 16) :
      (byteView t.mem).read64 (addr p.uniform.base j) = (byteView s.mem).read64 (addr p.uniform.base j) :=
    w.word_away (by omega) (by omega) (by omega)
  have base := saved 0 (by decide)
  simp [addr] at base
  refine ⟨base.trans h.output.size,(saved 8 (by decide)).trans h.output.offset,
    (saved 16 (by decide)).trans h.output.count,?_⟩
  have prior := w.away (k := 24) h.output.bytes (by omega) (by omega) (by omega)
  rw [p.advance]
  apply Holds.append prior
  have next := h.digest.take (Crypto.BlsXmd.amount p.n i)

  have sub : Holds (byteView s.mem) (s.regs.get .rsi) ((sha (p.pre i)).extract 0 (Crypto.BlsXmd.amount p.n i)) := by
    rw [h.src];exact next
  have copy := CopyResult.data (t := t) (by rw [amount_size];exact path) sub
  rw [h.dest] at copy
  rw [size,addr_add]
  exact copy

theorem OutputReady.copy (h : OutputReady p s i) (ready : Loaded c s) :
    ∃ t, Path c s (p.outputLog i) t ∧ Frame p s t ∧ Written p t i ∧ t.rip = addr c.base 515 := by
  have bound := p.bound
  have short : Crypto.BlsXmd.amount p.n i ≤ 32 := Nat.min_le_right _ _
  have room := p.output_room i
  have size := hash_size (p.pre i)
  have fits : 40 + Crypto.BlsXmd.amount p.n i ≤ p.work.bytes := by omega
  have sep : p.work.Disjoint p.uniform := fun q both => p.separate q both.symm
  obtain ⟨t,path,prev,store⟩ := move_bytes ready (checked_copyByte_513 c.image) (by decide)
    h.pc h.live h.stable.direction p.window.valid p.valid
    (fun q hit => .inr (p.window.workHeld _ hit)) p.outputHeld h.src h.dest h.amount fits room
    (by omega) (disjoint_slices p.window.valid p.valid fits room sep)
  have same := store.apart p.valid room sep
  refine ⟨t,path,Frame.output store room,⟨h.stable.copy prev,h.tag.copy prev,prev.live,
    h.material.same same,h.commit prev,h.active,h.counters.same (store.apart p.valid room p.saveOutput),
    same.bytes p.window.valid h.digest (by omega)⟩,?_⟩
  rw [prev.next,h.pc,addr,BitVec.add_assoc];rfl

#print axioms amount_size
#print axioms Plan.output_room
#print axioms OutputReady.commit
#print axioms OutputReady.copy

end Crypto.BlsXmd.X86_64
