import Proofs.BlsXmd.X86Fill
import Proofs.BlsXmd.X86Loop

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

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.HMACSHA256.X86_64 (rangeEvents_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data zeroBlock withLength length_size triple_frame triple_data trunc_nat)

variable {seed : Bool}

def wordCount (seed : Bool) : Nat := if seed then 4 else 8

theorem Plan.fillAccess (p : Plan c) (seed : Bool) (n : Nat) (hn : n ≤ 8) (d : DataAccess)
    (seen : d ∈ (p.fillEvents seed n).flatMap (fun e => e.2.2)) : Granted c.auth d := by
  induction n with
  | zero => simp [Plan.fillEvents] at seen
  | succ i ih =>
    rw [Plan.fillEvents,List.flatMap_append,List.mem_append] at seen
    rcases seen with a|b
    · exact ih (by omega) a
    have h := record_data b
    have cap := p.bound
    cases seed <;> simp [wordRows,Plan.src,Plan.data,Plan.buf,addr_add] at h
    · subst d;exact p.window.write (by omega)
    · rcases h with rfl|rfl
      · exact p.window.read (by omega)
      · exact p.window.write (by omega)

theorem Filled.execute (f : Filled p s s seed 0) (ready : Loaded c s) :
    ∃ t, Path c s (p.fillEvents seed (wordCount seed)) t ∧ Filled p s t seed (wordCount seed) := by
  have bound : wordCount seed ≤ 8 := by cases seed <;> decide
  obtain ⟨result,seen⟩ := f.run _ bound
  have code : checkSequence (part c false) (startPC seed) (fillCode seed (wordCount seed)) = true := by
    cases seed
    · exact checked_zeroPad_169 c.image
    · exact checked_moveSeed_329 c.image
  have pc := f.pc
  simp only [Nat.mul_zero,Nat.add_zero] at pc
  refine ⟨_,?_,result⟩
  rw [← seen]
  apply ready.worker.run code pc result.live
  rw [accesses,seen]
  exact p.fillAccess seed _ bound

theorem Filled.keep (f : Filled p s t seed i) (h : Stable p s) (tag : Tagged p s)
    (path : Path c s ev t) : Stable p t ∧ Tagged p t := by
  have eq := f.regs
  exact ⟨⟨(eq _ (by decide) (by decide) (by decide)).trans h.stack,
    (eq _ (by decide) (by decide) (by decide)).trans h.len,
    (eq _ (by decide) (by decide) (by decide)).trans h.work,
    (eq _ (by decide) (by decide) (by decide)).trans h.output,path.df.trans h.direction⟩,
    (eq _ (by decide) (by decide) (by decide)).trans tag⟩

theorem Filled.writes (f : Filled p s t seed i) :
    Writes (byteView s.mem) (byteView t.mem) (addr p.work.base 368) (8* i) := by
  rw [f.mem];exact Writes.words _ _ _ _

theorem Filled.seedData (f : Filled p s t true 4) (material : Material p (byteView s.mem)) :
    Holds (byteView t.mem) p.data p.seed := by
  rw [f.mem]
  exact transfer_data material.seed p.data 4 p.seed_size (by decide)

theorem Filled.padding (f : Filled p s t false 8) : Holds (byteView t.mem) p.data zeroBlock := by
  rw [f.mem]
  change Holds (writeWords (byteView s.mem) p.data (fun _ => 0#64) 8) p.data zeroBlock
  generalize byteView s.mem = m
  intro i
  have hi : i.val < 64 := i.isLt
  let k : Fin 8 := ⟨i.val % 8,by omega⟩
  have eq : 8*(i.val/8)+k.val = i.val := by dsimp [k];omega
  have z := writeWords_byte m p.data (fun _ => 0#64)
    8 (i.val/8) k (by omega) (by decide)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,eq] at z
  change (writeWords m p.data (fun _ => 0#64) 8).read8
    (addr p.data i.val) = ((Array.replicate 64 (0 : UInt8))[i.val]).toBitVec
  simp [addr,z]


theorem SamePublic.fill (h : SamePublic p q) (seed : Bool) (i : Nat) :
    p.fillEvents seed i = q.fillEvents seed i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Plan.fillEvents,ih,Plan.wordEvents,h.base,Plan.src,h.buffer,Plan.data,h.work]

#print axioms Plan.fillAccess
#print axioms Filled.execute
#print axioms Filled.keep
#print axioms Filled.writes
#print axioms Filled.seedData
#print axioms Filled.padding
#print axioms SamePublic.fill

end Crypto.BlsXmd.X86_64
