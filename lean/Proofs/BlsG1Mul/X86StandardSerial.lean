import Proofs.BlsG1Mul.X86StandardEntryPhase
import Proofs.BlsG1Mul.X86OuterFrame

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsG1Mul.Standard.X86_64 (childWorkspace capture_frame work_inside_owned saved_inside_owned saved_work_disjoint
  link_owned_disjoint)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1 Fp)
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

structure ScalarPublic (s t : Cpu) : Prop where
  sp : s.regs.get .rsp = t.regs.get .rsp
  point : s.regs.get .rdi = t.regs.get .rdi
  scalar : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdx = t.regs.get .rdx
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

structure ScalarResult (s t : Cpu) (p : G1 Fp) : Prop where
  returned : Returned s t t
  value : pointValue (byteView t.mem) (s.regs.get .rdx) = coordinates p
  frame : ∀ addr, ¬(callerOwned s).Contains addr → ¬(pointRegion (s.regs.get .rdx)).Contains addr →
    (byteView t.mem).cells addr = (byteView s.mem).cells addr

structure SerialResources (base : Val) (auth : Authority) (s : Cpu) : Prop where
  capture : CaptureResources base auth s
  owned : (callerOwned s).Valid
  stackLink : (stackAndLink s).Valid
  linkValid : (entryLink s).Valid
  linkOutput : (pointRegion (s.regs.get .rdx)).Disjoint (entryLink s)
  ownedOutput : (callerOwned s).Disjoint (pointRegion (s.regs.get .rdx))
  ownedPoint : (callerOwned s).Disjoint (pointRegion (s.regs.get .rdi))
  ownedScalar : (callerOwned s).Disjoint ⟨s.regs.get .rsi,32⟩
  output : AddChild.FinalOutput base auth (capturedState s)
  outputCode : (pointRegion (s.regs.get .rdx)).Disjoint ⟨base,Crypto.Keccak256.byteLength instructions⟩
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  stackRead : ∀ i < 56, canonical ((entrySaved s).base+BitVec.ofNat 64 i) = true ∧
    auth.readable ((entrySaved s).base+BitVec.ofNat 64 i)

theorem entry_input_frame {base : Val} {a : Authority} {s : Cpu}
    (r : SerialResources base a s) (f : Seeded base a s (seededState s)) (addr : Val)
    (away : ¬(callerOwned s).Contains addr) :
    (byteView (seededState s).mem).cells addr = (byteView s.mem).cells addr :=
  (f.frame addr (fun h => away (work_inside_owned s r.owned addr h))).trans
    (capture_frame s r.capture.live r.capture.savedValid addr (fun h => away (saved_inside_owned s r.owned addr h)))

theorem seeded_input {base : Val} {a : Authority} {s : Cpu}
    (r : SerialResources base a s) (f : Seeded base a s (seededState s)) :
    pointValue (byteView (seededState s).mem) ((seededState s).regs.get .rbp) =
      pointValue (byteView s.mem) (s.regs.get .rdi) := by
  rw [f.point]
  apply Crypto.BlsG1Add.Standard.X86_64.point_agrees
  · simpa only [f.point] using f.res.pointValid
  · intro p hit
    exact entry_input_frame r f p (fun h => r.ownedPoint p ⟨h,hit⟩)

theorem seeded_scalar {base : Val} {a : Authority} {s : Cpu}
    (r : SerialResources base a s) (f : Seeded base a s (seededState s)) :
    readLimbs (seededState s).mem ((seededState s).regs.get .r13) = readLimbs s.mem (s.regs.get .rsi) := by
  let t := seededState s
  have valid : (⟨s.regs.get .rsi,32⟩ : Region).Valid := by
    simpa only [scalarRegion,f.scalar] using f.res.scalarValid
  have word (i : Nat) (small : i < 4) :
      t.mem.readSize .q (s.regs.get .rsi+BitVec.ofNat 64 (8 * i)) =
      s.mem.readSize .q (s.regs.get .rsi+BitVec.ofNat 64 (8 * i)) := by
    apply Crypto.BlsG1Double.Standard.X86_64.read64_agree
    intro j
    let addr := s.regs.get .rsi+BitVec.ofNat 64 (8 * i)+BitVec.ofNat 64 j.val
    have within : (⟨s.regs.get .rsi,32⟩ : Region).Contains addr := by
      dsimp only [addr]
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ valid _ (by change 8 * i + j.val < 32; have := j.isLt; omega)
    simpa only [byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using
      entry_input_frame r f addr (fun h => r.ownedScalar addr ⟨h,within⟩)
  rw [f.scalar]
  simp only [readLimbs,Crypto.P256.ModAdd.Words.mk.injEq]
  exact ⟨by simpa using word 0 (by decide),word 1 (by decide),word 2 (by decide),word 3 (by decide)⟩

theorem serial_restore {base : Val} {a : Authority} {s w l u : Cpu}
    (r : SerialResources base a s) (f : Seeded base a s (seededState s)) (sw : w = seededState s)
    {p : G1 Fp} (loop : LoopPhase w l)
    (res : RoundResources base a l) (post : FinalChildPost l u (base+687#64) p) :
    ∃ events, LinkedReplay (family base) a u events (execute restoreCaller u) ∧
      ScalarResult s (execute restoreCaller u) p ∧ events = Crypto.BlsG1Mul.Standard.X86_64.parentTrace restoreCaller u := by
  subst w
  have stack := loop.sp.trans f.stack
  have dst := loop.result.trans f.output
  have uStack := post.sp.trans stack
  have outsideOutput (addr : Val) (away : ¬(pointRegion (s.regs.get .rdx)).Contains addr) :
      ¬(pointRegion (l.regs.get .rbx)).Contains addr := by rw [dst]; exact away
  have across (addr : Val) (away : ¬(childWorkspace (activeStack s)).Contains addr)
      (out : ¬(pointRegion (s.regs.get .rdx)).Contains addr) :
      (byteView u.mem).cells addr = (byteView (capturedState s).mem).cells addr := by
    have h := post.frame addr (stack.symm ▸ away) (outsideOutput addr out)
    have k := loop.frame addr (f.stack.symm ▸ away)
    exact h.trans (k.trans (f.frame addr away))
  have link (addr : Val) (hit : (entryLink s).Contains addr) :
      (byteView u.mem).cells addr = (byteView s.mem).cells addr := by
    have away : ¬(callerOwned s).Contains addr := fun h => link_owned_disjoint s r.stackLink addr ⟨h,hit⟩
    have x := across addr (fun h => away (work_inside_owned s r.owned addr h))
      (fun h => r.linkOutput addr ⟨h,hit⟩)
    exact x.trans (capture_frame s r.capture.live r.capture.savedValid addr
      (fun h => away (saved_inside_owned s r.owned addr h)))
  have linkWord : u.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply Crypto.BlsG1Double.Standard.X86_64.read64_agree
    intro i
    simpa only [byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using
      link _ (caller_region_contains_offset _ r.linkValid i.val i.isLt)
  have saved (addr : Val) (hit : (entrySaved s).Contains addr) :
      u.mem.read addr = (pushedMemory s 6).read addr := by
    have mem := across addr (fun h => saved_work_disjoint s r.owned addr ⟨hit,h⟩)
      (fun h => r.ownedOutput addr ⟨saved_inside_owned s r.owned addr hit,h⟩)
    rw [show (capturedState s).mem = pushedMemory s 6 from (capture_effect s r.capture.live).memory] at mem
    simpa only [byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using mem
  have ready : ReturnReady s u := ⟨uStack,post.live,r.target,linkWord,r.capture.savedValid,saved⟩
  have code : Crypto.X86_64.FieldReplay.loaded instructions base u := by
    apply loaded_from_cells res.code res.codeValid
    intro addr hit
    exact post.frame addr (res.codeOutside addr hit) (outsideOutput addr (fun h => r.outputCode addr ⟨h,hit⟩))
  have data (i : Nat) (hi : i < 56) :
      canonical (u.regs.get .rsp+440#64+BitVec.ofNat 64 i) = true ∧
      a.readable (u.regs.get .rsp+440#64+BitVec.ofNat 64 i) := by
    have eq : u.regs.get .rsp+440#64 = (entrySaved s).base := by
      rw [uStack]
      unfold activeStack entrySaved Crypto.HMACSHA256.X86_64.savedBase
      bv_omega
    rw [eq]
    exact r.stackRead i hi
  obtain ⟨path,returned⟩ := restore_replay s u post.pc code res.codeAccess ready data
  refine ⟨_,path,⟨⟨returned.pc,returned.stack,returned.saved,returned.live,rfl,returned.status⟩,?_,?_⟩,rfl⟩
  · rw [returned.memory,← dst]
    exact post.output
  · intro addr away out
    rw [returned.memory]
    exact (across addr (fun h => away (work_inside_owned s r.owned addr h)) out).trans
      (capture_frame s r.capture.live r.capture.savedValid addr (fun h => away (saved_inside_owned s r.owned addr h)))

def traceBound := capture.length + (boundaryInfinityCode .entry).length + seedCounter.length +
  256 * roundCount + ((boundaryInfinityCode .finish).length + finalSiteCount) + restoreCaller.length

theorem scalar_serial_pair {base : Val} {a b : Authority} (s t : Cpu)
    (r : SerialResources base a s) (r' : SerialResources base b t) (same : ScalarPublic s t)
    (p q : G1 Fp)
    (pointS : pointValue (byteView s.mem) (s.regs.get .rdi) = coordinates p)
    (pointT : pointValue (byteView t.mem) (t.regs.get .rdi) = coordinates q) :
    ∃ x y e, LinkedReplay (family base) a s e x ∧ LinkedReplay (family base) b t e y ∧
      ScalarResult s x (Crypto.BlsG1Mul.reference (readLimbs s.mem (s.regs.get .rsi)).value p) ∧
      ScalarResult t y (Crypto.BlsG1Mul.reference (readLimbs t.mem (t.regs.get .rsi)).value q) ∧ e.length = traceBound := by
  let u := seededState s
  let v := seededState t
  obtain ⟨capS,fs⟩ := entry_replay s r.capture
  obtain ⟨capT,ft⟩ := entry_replay t r'.capture
  have entrySeen := entry_public s t r.capture r'.capture same.sp
  have us : u.regs.get .rsp = v.regs.get .rsp :=
    fs.stack.trans ((congrArg (fun x : Val => x-488#64) same.sp).trans ft.stack.symm)
  have pub : RoundPublic u v := ⟨us,fs.point.trans (same.point.trans ft.point.symm),
    fs.scalar.trans (same.scalar.trans ft.scalar.symm)⟩
  obtain ⟨l,m,events,loopS,loopT,ls,lt,countLoop⟩ := loop_pair 255 (by decide) u v
    (fs.res.site fs.pc fs.live) (ft.res.site ft.pc ft.live) fs.res ft.res fs.counter ft.counter
    p q G1.zero G1.zero _ _
    (congrArg Crypto.P256.ModAdd.Words.value (seeded_scalar r fs))
    (congrArg Crypto.P256.ModAdd.Words.value (seeded_scalar r' ft))
    ((seeded_input r fs).trans pointS) ((seeded_input r' ft).trans pointT)
    fs.zero ft.zero pub
  have sl := resources_move fs.res ls.stable.sp ls.stable.point ls.stable.scalar ls.stable.frame
  have tl := resources_move ft.res lt.stable.sp lt.stable.point lt.stable.scalar lt.stable.frame
  have locS := (capture_effect s r.capture.live)
  have locT := (capture_effect t r'.capture.live)
  have lStack := ls.stable.sp.trans fs.stack
  have mStack := lt.stable.sp.trans ft.stack
  have lDest := ls.stable.result.trans fs.output
  have mDest := lt.stable.result.trans ft.output
  obtain ⟨i,j,publish,finS,finT,is,js,countFinish⟩ := finish_pair l m _ _
    (sl.site ls.pc ls.live) (tl.site lt.pc lt.live) sl tl
    (final_output_move r.output (lStack.trans locS.stack.symm) (lDest.trans locS.out.symm))
    (final_output_move r'.output (mStack.trans locT.stack.symm) (mDest.trans locT.out.symm))
    ls.point lt.point ((pub.move_loop ls.stable lt.stable).sp) (lDest.trans (same.output.trans mDest.symm))
  obtain ⟨rest,retS,resultS,rfl⟩ := serial_restore r fs rfl ls.stable sl is
  obtain ⟨rest,retT,resultT,rfl⟩ := serial_restore r' ft rfl lt.stable tl js
  have leaveSeen := restore_public i j is.live js.live (is.pc.trans js.pc.symm)
    ((is.sp.trans lStack).trans ((congrArg (fun x : Val => x-488#64) same.sp).trans (js.sp.trans mStack).symm))
  have capT' : LinkedReplay (family base) b t (entryTrace s) v :=
    Eq.mp (congrArg (fun e : List Event => LinkedReplay (family base) b t e v) entrySeen.symm) capT
  have retT' : LinkedReplay (family base) b j (Crypto.BlsG1Mul.Standard.X86_64.parentTrace restoreCaller i)
      (execute restoreCaller j) :=
    Eq.mp (congrArg (fun e : List Event => LinkedReplay (family base) b j e (execute restoreCaller j)) leaveSeen.symm) retT
  refine ⟨execute restoreCaller i,execute restoreCaller j,((entryTrace s ++ events) ++ publish) ++ Crypto.BlsG1Mul.Standard.X86_64.parentTrace restoreCaller i,?_,?_,?_,?_,?_⟩
  · have capS' : LinkedReplay (family base) a s (entryTrace s) u := capS
    exact ((capS'.append loopS).append finS).append retS
  · exact ((capT'.append loopT).append finT).append retT'
  · exact resultS
  · exact resultT
  · simp only [List.length_append,countLoop,countFinish,parent_trace_length,traceBound,entryTrace]


#print axioms scalar_serial_pair
end Crypto.BlsG1Mul.Standard.X86_64
