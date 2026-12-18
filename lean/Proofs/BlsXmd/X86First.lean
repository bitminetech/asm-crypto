import Proofs.BlsXmd.X86FillPath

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

def forSeed (s : Cpu) : Cpu :=
  {s with regs := (s.regs.set .rcx (s.regs.get .r13)).set .rdx (s.regs.get .r13+360#64)
          rip := s.rip+11#64}

theorem seed_run (live : s.ms = none) : X86.run seedArgs s = forSeed s ∧
    rangeEvents seedArgs s = record s.rip seedArgs [[],[]] := by
  simp (disch := exact live) only [seedArgs,X86.run,List.foldl_cons,List.foldl_nil,
    record,rangeEvents,lea_q]
  simp (config := {decide := true}) [forSeed,Regs.get_set_ne,BitVec.add_assoc,localAccesses,
    dataAccesses]

def initialRows (sp : Val) : Rows := [[wr sp],[wr (sp+8#64)]]

def initialized (s : Cpu) : Cpu :=
  {s with mem := (s.mem.writeSize .q (s.regs.get .rsp) 1#64).writeSize .q (s.regs.get .rsp+8#64) 0#64
          rip := s.rip+17#64}

theorem init_run (live : s.ms = none) : X86.run counters s = initialized s ∧
    rangeEvents counters s = record s.rip counters (initialRows (s.regs.get .rsp)) := by
  simp (disch := exact live) only [counters,X86.run,List.foldl_cons,List.foldl_nil,record,
    initialRows,rangeEvents,store_imm_q]
  simp [initialized,BitVec.add_assoc,localAccesses,dataAccesses,operandAccess,wr,Size.bytes,Ea.addr,Ea.offset]

theorem Stable.initial (g : Stable p s) (tag : Tagged p s) (live : s.ms = none)
    (pc : s.rip = addr c.base 385) (mat : Material p (byteView s.mem))
    (out : Published p (byteView s.mem) 0) (seed : Holds (byteView s.mem) p.data p.seed)
    (ready : Loaded c s) :
    Path c s (record (addr c.base 385) counters (initialRows p.sp)) (initialized s) ∧
    Frame p s (initialized s) ∧ RoundStart p (initialized s) 0 := by
  obtain ⟨run,seen⟩ := init_run live
  have one := p.slotWrite (i := 0) (by decide)
  have two : Granted c.auth (wr (p.sp+8#64)) := p.slotWrite (i := 8) (by decide)
  simp [addr] at one
  have path := ready.worker.recorded (checked_counters_385 c.image) pc
    (by rw [run];exact live) seen (by simp [initialRows,g.stack,one,two])
  rw [run,pc,g.stack] at path
  have eq : byteView (initialized s).mem =
      ((byteView s.mem).write64 (addr p.sp 0) 1#64).write64 (addr p.sp 8) 0#64 := by
    simp [initialized,byteView_write64,g.stack,addr]
  have store : Writes (byteView s.mem) (byteView (initialized s).mem) (addr p.sp 0) 16 := by
    rw [eq]
    apply (Writes.word _ _ 1#64).join (k := 8)
    rw [addr_add];exact Writes.word _ _ _
  have away {r : Region} := store.apart (r := r) (w := p.save) p.saves (by change 0+16 ≤ 80;decide)
  have work := away (r := p.work) (fun q both => p.saveWork q both.symm)
  have uniform := away (r := p.uniform) (fun q both => p.saveOutput q both.symm)
  have cap := p.bound
  have size := p.seed_size
  refine ⟨path,Frame.slots store (by decide),⟨⟨g.stack,g.len,g.work,g.output,g.direction⟩,tag,live,
    mat.same work,out.same uniform,rounds_positive _,⟨?_,?_⟩⟩,?_,
    work.bytes (i := 368) (a := p.seed) p.window.valid seed (by omega)⟩
  · rw [slotWord,byteView_read64,eq]
    rw [(Writes.word _ (addr p.sp 8) 0#64).word_away (k := 0) (by decide) (by decide) (by decide)]
    exact ARM64.read_word _ _ _
  · rw [slotWord,byteView_read64,eq,ARM64.read_word]
    simp [written]
  · change s.rip+17#64 = _
    rw [pc,addr,BitVec.add_assoc];rfl

structure Seeded (p : Plan c) (s : Cpu) : Prop where
  stable : Stable p s
  tag : Tagged p s
  live : s.ms = none
  pc : s.rip = addr c.base 318
  material : Material p (byteView s.mem)
  output : Published p (byteView s.mem) 0

def Plan.beginLog (p : Plan c) :=
  record (addr c.base 318) seedArgs [[],[]] ++ p.fillEvents true 4 ++
    record (addr c.base 385) counters (initialRows p.sp)

theorem Seeded.start (r : Seeded p s) (ready : Loaded c s) :
    ∃ t, Path c s p.beginLog t ∧ Frame p s t ∧ RoundStart p t 0 := by
  obtain ⟨run,seen⟩ := seed_run r.live
  have first := ready.worker.recorded (checked_seedArgs_318 c.image) r.pc
    (by rw [run];exact r.live) seen (by simp)
  rw [run,r.pc] at first
  have g := r.stable
  have h : Stable p (forSeed s) := by
    constructor <;> simp (config := {decide := true}) [forSeed,Regs.get_set_ne,g.stack,g.len,
      g.output,g.work,g.direction]
  have tag : Tagged p (forSeed s) := by
    simpa (config := {decide := true}) [Tagged,forSeed,Regs.get_set_ne] using r.tag
  have beginFill : Filled p (forSeed s) (forSeed s) true 0 := by
    refine ⟨r.live,?_,?_,?_,by simp,fun _ _ _ _ => rfl,rfl⟩
    · change s.rip+11#64 = _
      rw [r.pc,addr,BitVec.add_assoc];rfl
    · simp (config := {decide := true}) [forSeed,Regs.get_set_ne,g.work,Plan.src,addr]
    · simp [forSeed,g.work,addr];exact p.buf_data
  obtain ⟨t,path,f⟩ := beginFill.execute (ready.keep first)
  obtain ⟨stable,tagged⟩ := f.keep h tag path
  have w : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base 368) 32 := f.writes
  have cap := p.bound
  have fit : 368+32 ≤ p.work.bytes := by omega
  have prev := first.append path
  obtain ⟨last,frame,post⟩ := stable.initial tagged f.live f.pc
    (r.material.store w fit (by decide)) (r.output.store w fit) (f.seedData r.material) (ready.keep prev)
  exact ⟨_,prev.append last,(Frame.work w fit).trans frame,post⟩

theorem SamePublic.beginLog (h : SamePublic p q) : p.beginLog = q.beginLog := by
  simp only [Plan.beginLog,h.base,h.sp,h.fill]

#print axioms seed_run
#print axioms init_run
#print axioms Stable.initial
#print axioms Seeded.start
#print axioms SamePublic.beginLog

end Crypto.BlsXmd.X86_64
