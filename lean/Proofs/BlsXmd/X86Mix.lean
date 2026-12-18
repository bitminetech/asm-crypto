import Proofs.BlsXmd.X86Operations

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

def mixPart (i : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .r13,disp := BitVec.ofNat 64 (8* i)}),4⟩,
   ⟨.bin .xor .q (.reg .rax) (.mem {base := some .r13,disp := BitVec.ofNat 64 (32+8* i)}),4⟩,
   ⟨.mov .q (.mem {base := some .r13,disp := BitVec.ofNat 64 (360+8* i)}) (.reg .rax),7⟩]

def mixedWord (s : Cpu) (i : Nat) :=
  (byteView s.mem).read64 (addr (s.regs.get .r13) (8* i)) ^^^
  (byteView s.mem).read64 (addr (s.regs.get .r13) (32+8* i))

def mixRows (buf : Val) (i : Nat) : Rows :=
  [[rd (addr buf (8* i))],[rd (addr buf (32+8* i))],[wr (addr buf (360+8* i))]]

def mixLog (pc buf : Val) (i : Nat) := record (addr pc (15* i)) (mixPart i) (mixRows buf i)

def mixState (s : Cpu) (i : Nat) : Cpu :=
  let x := s.mem.readSize .q (addr (s.regs.get .r13) (8* i))
  let y := s.mem.readSize .q (addr (s.regs.get .r13) (32+8* i))
  let z := x ^^^ y
  {s with regs := (s.regs.set .rax x).set .rax z
          flags := Flags.logic .q z s.undefBit.1 s.flags
          oracle := s.undefBit.2.oracle
          rip := s.rip + 15#64
          mem := s.mem.writeSize .q (addr (s.regs.get .r13) (360+8* i)) z}

theorem mix_run (live : s.ms = none) (i : Nat) :
    X86.run (mixPart i) s = mixState s i := by
  simp (disch := exact live) only [mixPart,X86.run,List.foldl_cons,List.foldl_nil,readQ,xorRM,store_reg_q]
  simp (config := {decide := true}) [mixState,Regs.get_set_ne,addr,BitVec.add_assoc,Cpu.undefBit]

theorem mix_events (live : s.ms = none) (i : Nat) :
    rangeEvents (mixPart i) s = record s.rip (mixPart i) (mixRows (s.regs.get .r13) i) := by
  simp (disch := exact live) only [mixPart,rangeEvents,mixRows,record,readQ,xorRM]
  simp (config := {decide := true}) [rd,wr,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes,addr]

def mixed (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => mixState (mixed s n) n

structure Mixed (s t : Cpu) (n : Nat) : Prop where
  pc : t.rip = addr s.rip (15*n)
  live : t.ms = none
  regs : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  mem : byteView t.mem = writeWords (byteView s.mem) (addr (s.regs.get .r13) 360) (mixedWord s) n

theorem Mixed.read (m : Mixed s t n) (hn : n < 4) {i : Nat} (hi : i+8 ≤ 64) :
    t.mem.readSize .q (addr (t.regs.get .r13) i) =
      (byteView s.mem).read64 (addr (s.regs.get .r13) i) := by
  rw [m.regs _ (by decide),byteView_read64,m.mem]
  exact (Writes.words _ _ _ n).word_away (by omega) (by omega) (by omega)

theorem mixed_effect (live : s.ms = none) (n : Nat) (hn : n ≤ 4) : Mixed s (mixed s n) n := by
  induction n with
  | zero =>
    refine ⟨?_,live,fun _ _ => rfl,rfl⟩
    simp [mixed,addr]
  | succ n ih =>
    have prior := ih (by omega)
    let t := mixed s n
    rw [mixed]
    refine ⟨?_,prior.live,?_,?_⟩
    · change t.rip + 15#64 = _
      rw [show t.rip = _ from prior.pc,addr,BitVec.add_assoc]
      simp [addr,Nat.mul_succ,BitVec.ofNat_add]
    · intro r hr
      simp only [mixState,Regs.get_set_ne _ _ _ _ hr.symm,prior.regs _ hr]
    · simp only [mixState,byteView_write64,prior.read hn (i := 8*n) (by omega),
        prior.read hn (i := 32+8*n) (by omega),prior.mem]
      simp only [prior.regs _ (by decide : GPR.r13 ≠ .rax)]
      rw [writeWords]
      simp only [mixedWord,addr,BitVec.ofNat_add,BitVec.add_assoc]

theorem runJoin (a b : List Instr) (s : Cpu) : X86.run (a ++ b) s = X86.run b (X86.run a s) := by
  simp only [X86.run,List.foldl_append]

theorem mix_all (live : s.ms = none) :
    X86.run mixWords s = mixed s 4 ∧
    rangeEvents mixWords s = mixLog s.rip (s.regs.get .r13) 0 ++ mixLog s.rip (s.regs.get .r13) 1 ++
      mixLog s.rip (s.regs.get .r13) 2 ++ mixLog s.rip (s.regs.get .r13) 3 := by
  have code : mixWords = mixPart 0 ++ mixPart 1 ++ mixPart 2 ++ mixPart 3 := rfl
  have aux (i : Nat) (hi : i ≤ 4) :
      X86.run (mixPart i) (mixed s i) = mixed s (i+1) ∧
      rangeEvents (mixPart i) (mixed s i) = mixLog s.rip (s.regs.get .r13) i := by
    have h := mixed_effect live i hi
    rw [mix_run h.live,mix_events h.live,h.pc,h.regs _ (by decide)]
    exact ⟨rfl,rfl⟩
  rw [code]
  have zero : X86.run (mixPart 0) s = mixed s 1 := (aux 0 (by decide)).1
  have first : rangeEvents (mixPart 0) s = mixLog s.rip (s.regs.get .r13) 0 := (aux 0 (by decide)).2
  simp only [rangeEvents_append,runJoin,zero,first,(aux 1 (by decide)).1,
    (aux 1 (by decide)).2,(aux 2 (by decide)).1,(aux 2 (by decide)).2,
    (aux 3 (by decide)).1,(aux 3 (by decide)).2,and_self]

#print axioms mix_run
#print axioms mix_events
#print axioms Mixed.read
#print axioms mixed_effect
#print axioms runJoin
#print axioms mix_all

end Crypto.BlsXmd.X86_64
