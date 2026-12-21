import Proofs.KzgRecoverCellsAndKzgProofs.ARMZeroCursor

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {site : Site} {c : Context} {s t : State} {q : Address} {n : Nat}
abbrev Events := Transform.Log

theorem tick_trace (s t : State) (a : Write s) (b : Write t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (p : ptr s = ptr t) (n : left s = left t) :
    decodedEvents iteration s = decodedEvents iteration t := by
  obtain ⟨one,two⟩ := a
  obtain ⟨three,four⟩ := b
  rw [p] at one two
  simp (config := {decide := true}) [ptr,left,State.readReg64,RegFile.read] at one two three four p n
  by_cases endAt : (AddWithCarry64 (t.regs.regs 10#5) 18446744073709551614#64 true).2.z = true
  all_goals simp (config := {decide := true}) [decodedEvents,iteration,instructionObservation,dataAccesses,
    execInstWithSvc,execStp,execAddSubImm,evalAddSub,State.setPState,ConditionHolds,State.setPC,
    State.readReg,State.writeReg,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    evalAddrMode,MemWidth.bytes,Memory.writeSized,State.readReg64,State.writeReg64,State.advancePC,
    State.setMem,RegFile.write,RegFile.read,one,two,three,four,pc,sp,p,n,endAt]

#print axioms tick_trace

structure Result (site : Site) (c : Context) (q : Address) (n : Nat) (s : State) (log : Events) (t : State) : Prop where
  path : Path c s log t
  keep : Transform.Keep s t
  sum : t.readReg64 .x28 = s.readReg64 .x28 ∧ t.readReg64 .x27 = s.readReg64 .x27
  data : Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear q (16*n) s.mem t.mem
  pc : t.pc = c.base + site.after
  live : t.status = .Running
  length : log.length = 3*n

attribute [local irreducible] tick

theorem Cursor.exit (h : Cursor site c q 0 s) : Result site c q 0 s [] s := by
  exact ⟨.nil _ h.live,by simp [Transform.Keep],⟨rfl,rfl⟩,Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear.empty _ _,h.pc,h.live,rfl⟩

theorem Cursor.prepend {f : State} {log : Events}
    (h : Cursor site c q (n+1) s) (a : supply c (n+1) s)
    (tail : Result site c (q+16#64) n (tick s) log f) :
    Result site c q (n+1) s (decodedEvents iteration s ++ log) f := by
  obtain ⟨_,_,keep,reg,mem⟩ := h.next a
  refine ⟨(h.path a).append tail.path,keep.trans tail.keep,⟨tail.sum.1.trans reg.1,tail.sum.2.trans reg.2⟩,?_,tail.pc,tail.live,?_⟩
  · have fit : 16 + 16*n < 2^64 := by
      have := h.fit
      omega
    rw [show 16*(n+1) = 16 + 16*n by omega]
    exact mem.extend tail.data fit
  · rw [List.length_append,tail.length]
    change 3 + 3*n = _
    omega

theorem Cursor.paired (h : Cursor site c q n s) (g : Cursor site c q n t)
    (a : supply c n s) (b : supply c n t) (sp : s.sp = t.sp) :
    ∃ log m k, Result site c q n s log m ∧ Result site c q n t log k := by
  induction n generalizing q s t with
  | zero => exact ⟨_,_,_,h.exit,g.exit⟩
  | succ n ih =>
    have one := h.next a
    have two := g.next b
    obtain ⟨log,m,k,first,second⟩ := ih one.1 two.1 one.2.1 two.2.1
      (one.2.2.1.1.trans (sp.trans two.2.2.1.1.symm))
    have eq := tick_trace s t (by rw [supply] at a; exact a.1) (by rw [supply] at b; exact b.1)
      (h.pc.trans g.pc.symm) sp (h.dst.trans g.dst.symm)
      (BitVec.eq_of_toNat_eq (h.count.trans g.count.symm))
    refine ⟨_,m,k,h.prepend a first,?_⟩
    rw [eq]
    exact g.prepend b second

#print axioms Cursor.exit
#print axioms Cursor.prepend
#print axioms Cursor.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
