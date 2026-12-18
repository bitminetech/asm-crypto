import Proofs.BlsXmd.X86EnterHash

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

structure Called (c : Context) (sp : Val) (w : Region) (s t : Cpu) (site : HashSite)
    (a : ByteArray) (log : List Event) : Prop where
  before : Packet c sp w s site a
  win : Window c sp w
  ready : Loaded c s
  result : HashReturn (site.entry c s) t
  data : Holds (byteView t.mem) (addr w.base site.outOff) (sha a)
  observed : ∃ tail, HashRun c a (site.entry c s) t tail ∧
    log = (site.headerLog c.base w.base ++ site.edgeLog c sp) ++ tail

theorem Packet.execute (p : Packet c sp w s site a) (win : Window c sp w)
    (ready : Loaded c s) : ∃ t log, Path c s log t ∧ Called c sp w s t site a log := by
  have front := p.enter win ready
  obtain ⟨out,log,path,run,result,data⟩ := (p.prepared win ready).invoke win (ready.keep front)
  exact ⟨out,_,front.append path,p,win,ready,result,data,log,run,rfl⟩

theorem Called.pc (h : Called c sp w s t site a ev) : t.rip = site.link c.base :=
  h.result.pc.trans h.before.link

theorem Called.stack (h : Called c sp w s t site a ev) : t.regs.get .rsp = sp := by
  rw [h.result.stack,h.before.stackIn]
  exact BitVec.sub_add_cancel sp 8#64

theorem Called.kept (h : Called c sp w s t site a ev) (i : Fin 6) :
    t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i) := by
  have safe : ∀ j : Fin 6, Crypto.X86_64.savedReg j ≠ .rsp ∧ Crypto.X86_64.savedReg j ≠ .rax ∧
      Crypto.X86_64.savedReg j ≠ .rdi ∧ Crypto.X86_64.savedReg j ≠ .rsi := by decide +kernel
  obtain ⟨r,ax,di,si⟩ := safe i
  rw [h.result.saved,HashSite.entry,(call_registers _ _).2.1 _ r,site.keep s _ ax di si]

theorem Called.steps (h : Called c sp w s t site a ev) :
    ev.length = 7 + hashSteps c.image a.size := by
  obtain ⟨log,run,rfl⟩ := h.observed
  rw [List.length_append,run.steps]
  cases site <;> rfl

variable {w' r : Region} {sp' : Val}

theorem Called.public (l : Called c sp w s t site a ev) (k : Called d sp' w' u v site b trace)
    (image : c.image = d.image) (base : c.base = d.base) (top : sp = sp')
    (work : w.base = w'.base) (size : a.size = b.size) : ev = trace := by
  obtain ⟨left,x,rfl⟩ := l.observed
  obtain ⟨right,y,rfl⟩ := k.observed
  have address : c.sha = d.sha := by rw [Context.sha,Context.sha,base,image]
  have same : left = right := by
    apply x.public y image address
    refine ⟨?_,?_,?_,?_,rfl,size⟩
    · rw [l.before.source,k.before.source,work]
    · rw [l.before.dest,k.before.dest,work]
    · rw [l.before.stackIn,k.before.stackIn,top]
    · rw [l.before.link,k.before.link,base]
  rw [same,HashSite.edgeLog,HashSite.edgeLog,base,image,top,work]

theorem view_cell {m n : Mem} {p : Val} (eq : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by
  simp only [byteView,Arm64.Memory.ofFn,eq]

theorem Called.outside (h : Called c sp w s t site a ev)
    (stack : r.Disjoint (stackRegion sp 512))
    (dst : r.Disjoint (regionSlice w site.outOff 32)) :
    Same (byteView (site.entry c s).mem) (byteView t.mem) r := by
  have p := h.before.prepared h.win h.ready
  intro q hit
  apply view_cell
  apply h.result.frame
  · rw [p.dst];exact fun x => dst _ ⟨hit,x⟩
  · rw [p.frame];exact fun x => stack _ ⟨hit,x⟩

theorem Called.apart (h : Called c sp w s t site a ev)
    (stack : r.Disjoint (stackRegion sp 512)) (work : r.Disjoint w) :
    Same (byteView s.mem) (byteView t.mem) r := by
  have size : 344+(24+a.size) ≤ w.bytes := h.before.fit.extent
  have first := h.before.header.apart h.win.valid (by omega) work
  have push := h.before.pushed.apart (stackRegion_valid _ _ h.win.available)
    (by change _ ≤ 512;decide) stack
  refine (first.trans push).trans (h.outside stack ?_)
  exact fun q both => work q ⟨both.1,regionSlice_inside _ _ _ h.win.valid
    (h.before.prepared h.win h.ready).outBound q both.2⟩

theorem Called.beforeHeader (h : Called c sp w s t site a ev) {i n : Nat}
    (early : i+n ≤ 344) (apart : i+n ≤ site.outOff ∨ site.outOff+32 ≤ i) :
    Same (byteView s.mem) (byteView t.mem) (regionSlice w i n) := by
  have size : 344+(24+a.size) ≤ w.bytes := h.before.fit.extent
  have sub := regionSlice_inside w i n h.win.valid (by omega)
  have stack : (regionSlice w i n).Disjoint (stackRegion sp 512) :=
    fun q both => h.win.workStack q ⟨sub _ both.1,both.2⟩
  have first := h.before.header.within h.win.valid (by omega : 344+24 ≤ w.bytes)
    (regionSlices_disjoint w i n 344 24 h.win.valid early (by omega))
  have push := h.before.pushed.apart (stackRegion_valid _ _ h.win.available)
    (by change _ ≤ 512;decide) stack
  refine (first.trans push).trans (h.outside stack ?_)
  rcases apart with lo|hi
  · exact regionSlices_disjoint _ _ _ _ _ h.win.valid lo (h.before.prepared h.win h.ready).outBound
  · exact fun q both => regionSlices_disjoint _ _ _ _ _ h.win.valid hi (by omega : i+n ≤ w.bytes)
      q ⟨both.2,both.1⟩

#print axioms Packet.execute
#print axioms Called.pc
#print axioms Called.stack
#print axioms Called.kept
#print axioms Called.steps
#print axioms Called.public
#print axioms view_cell
#print axioms Called.outside
#print axioms Called.apart
#print axioms Called.beforeHeader

end Crypto.BlsXmd.X86_64
