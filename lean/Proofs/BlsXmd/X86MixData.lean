import Proofs.BlsXmd.X86Mix
import Proofs.BlsXmd.X86Frame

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

def Plan.mixLog (p : Plan c) :=
  let pc := addr c.base 527
  Crypto.BlsXmd.X86_64.mixLog pc p.buf 0 ++ Crypto.BlsXmd.X86_64.mixLog pc p.buf 1 ++
    Crypto.BlsXmd.X86_64.mixLog pc p.buf 2 ++ Crypto.BlsXmd.X86_64.mixLog pc p.buf 3

theorem Plan.mix_access (p : Plan c) (pc : Val) (n : Nat) (hn : n < 4) (d : DataAccess)
    (seen : d ∈ (Crypto.BlsXmd.X86_64.mixLog pc p.buf n).flatMap (fun e => e.2.2)) :
    Granted c.auth d := by
  have cap := p.bound
  have hit := record_data seen
  simp only [mixRows,Plan.buf,addr_add,List.flatten_cons,List.nil_append,List.cons_append,
    List.flatten_nil,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · exact p.window.read (by omega)
  · exact p.window.read (by omega)
  · exact p.window.write (by omega)

theorem Stable.mix (h : Stable p s) (live : s.ms = none) (pc : s.rip = addr c.base 527)
    (ready : Loaded c s) :
    Path c s p.mixLog (mixed s 4) ∧ Stable p (mixed s 4) ∧
    Writes (byteView s.mem) (byteView (mixed s 4).mem) (addr p.work.base 368) 32 := by
  have m := mixed_effect live 4 (by decide)
  obtain ⟨run,seen⟩ := mix_all live
  rw [pc,h.work] at seen
  have path : Path c s p.mixLog (mixed s 4) := by
    rw [← run, show p.mixLog = _ from seen.symm]
    refine ready.worker.run (checked_mixWords_527 c.image) pc (run ▸ m.live) ?_
    intro d hit
    rw [accesses,seen] at hit
    simp only [List.flatMap_append,List.mem_append] at hit
    rcases hit with ((a|b)|g)|k
    · exact p.mix_access _ 0 (by decide) d a
    · exact p.mix_access _ 1 (by decide) d b
    · exact p.mix_access _ 2 (by decide) d g
    · exact p.mix_access _ 3 (by decide) d k
  refine ⟨path,⟨(m.regs _ (by decide)).trans h.stack,(m.regs _ (by decide)).trans h.len,
    (m.regs _ (by decide)).trans h.work,(m.regs _ (by decide)).trans h.output,
    path.df.trans h.direction⟩,?_⟩
  rw [m.mem,h.work,Plan.buf,addr_add]
  exact Writes.words _ _ _ 4

theorem mix_data (h : Stable p s) (live : s.ms = none)
    (mat : Material p (byteView s.mem)) (digest : Holds (byteView s.mem) (addr p.work.base 40) (sha (p.pre i))) :
    Holds (byteView (mixed s 4).mem) p.data (previous p.seed p.suffix (i+1)) := by
  have m := mixed_effect live 4 (by decide)
  have sz := p.seed_size
  have ds := hash_size (p.pre i)
  rw [m.mem,h.work,Plan.buf,addr_add]
  intro l
  have hi : l.val < 32 := by
    exact Nat.lt_of_lt_of_eq l.isLt (previous_size sz p.suffix (i+1))
  let j := l.val / 8
  let k : Fin 8 := ⟨l.val % 8,by omega⟩
  have atByte : 8* j + k.val = l.val := by dsimp [j,k];omega
  have small : j < 4 := by unfold j;omega
  have w : WordAt (previous p.seed p.suffix (i+1)) (8* j) (mixedWord s j) := by
    rw [mixedWord,h.work,Plan.buf]
    have same : addr (addr p.work.base 8) (32+8* j) = addr (addr p.work.base 40) (8* j) := by
      rw [addr_add,addr_add,← Nat.add_assoc]
    rw [same]
    exact xor_next (mat.seed.word _ (by omega)) (digest.word _ (by omega))
  obtain ⟨_,eq⟩ := w k.val k.isLt
  have output := writeWords_byte (byteView s.mem) p.data (mixedWord s) 4 j k small (by decide)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,atByte] at output
  change (writeWords _ p.data _ 4).read8 (p.data + BitVec.ofNat 64 l.val) = _
  rw [output,eq]
  simp only [atByte]

#print axioms Plan.mix_access
#print axioms Stable.mix
#print axioms mix_data

end Crypto.BlsXmd.X86_64
