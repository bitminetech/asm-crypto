import Proofs.BlsFp2Mul.X86Trace
import Proofs.BlsPsi.X86ADXCoordinateStage
import Proofs.BlsPsi2.X86Public

namespace Crypto.BlsPsi.X86_64.ADX

open X86
open Crypto.X86_64 (Event linear)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate.X86_64 (copyWord)
open Crypto.BlsPsi2.X86_64 (quiet quiet_public)
open Crypto.Poly1305.X86_64 (operationChecked localAccesses)
open Neg (inputAddr resultAddr)
open Crypto.BlsFpNeg.X86_64 (stackAddr)

theorem local_projection (ops : List Instr) (s : Cpu) :
    localTrace ops s = Crypto.BlsPsi2.X86_64.localTrace ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [localTrace,Crypto.BlsPsi2.X86_64.localTrace,ih]

theorem local_append (a b : List Instr) (s : Cpu) :
    localTrace (a++b) s = localTrace a s ++ localTrace b (execute a s) := by
  simpa only [local_projection] using Crypto.BlsPsi2.X86_64.local_append a b s

private theorem copy_projection {ops : List Instr} (verified : ops.all Crypto.BlsFp2Mul.X86_64.wrapperShape = true)
    (s : Cpu) : localTrace ops s = Crypto.BlsG1Neg.X86_64.observations ops s := by
  have eq : localTrace ops s = Crypto.AES128CTR.X86_64.observations ops s := by
    induction ops generalizing s with
    | nil => rfl
    | cons i tail ih =>
      rw [List.all_cons,Bool.and_eq_true] at verified
      have data : localAccesses s i = Crypto.AES128CTR.X86_64.ctrAccesses s i := by
        rcases i with ⟨op,len⟩
        cases op <;> simp [Crypto.BlsFp2Mul.X86_64.wrapperShape] at verified
        all_goals rfl
      rw [localTrace,Crypto.AES128CTR.X86_64.observations,data,ih verified.2]
  exact eq.trans (Crypto.BlsFp2Mul.X86_64.copy_observations verified)

theorem real_copy_public {s t : Cpu} (y : Bool) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    localTrace (realCode y) s = localTrace (realCode y) t := by
  let ops := (List.replicate 6 copyWord).flatten
  have access : quiet (realSetup y) := by
    intro i h u
    simp only [realSetup,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> cases y <;> rfl
  have a := real_arguments y s ls
  have b := real_arguments y t lt
  have head := quiet_public (realSetup y) (by cases y <;> decide +kernel) access a.live b.live pc
  have checked : ops.all Crypto.BlsFp2Mul.X86_64.wrapperShape = true := by decide +kernel
  have shape : ops = Crypto.BlsG1Neg.X86_64.copySequence 6 := by decide +kernel
  have whereAt : (execute (realSetup y) s).rip = (execute (realSetup y) t).rip := by rw [a.pc,b.pc,pc]
  rw [realCode,local_append,local_append,show localTrace (realSetup y) s = localTrace (realSetup y) t by simpa only [local_projection] using head]
  rw [copy_projection checked,copy_projection checked,shape,
    Crypto.BlsG1Neg.X86_64.copy_sequence_events 6 _ a.live,Crypto.BlsG1Neg.X86_64.copy_sequence_events 6 _ b.live]
  have pointers (u : Cpu) (live : u.ms = none) :
      (execute (realSetup y) u).regs.get .rcx = u.regs.get .rsp+coordinateOffset y ∧
        (execute (realSetup y) u).regs.get .rdx = u.regs.get .rsp+192#64 :=
    ⟨(real_arguments y u live).source,(real_arguments y u live).target⟩
  rw [(pointers s ls).1,(pointers s ls).2,(pointers t lt).1,(pointers t lt).2,whereAt,sp]

theorem negate_setup_public {s t : Cpu} (y : Bool) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    negateTrace y s = negateTrace y t := by
  have access : quiet (negateSetup y) := by
    intro i h u
    simp only [negateSetup,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> cases y <;> rfl
  have eq := quiet_public (negateSetup y) (by cases y <;> decide +kernel) access
    ((congrArg Cpu.ms (negate_setup y s ls)).trans ls) ((congrArg Cpu.ms (negate_setup y t lt)).trans lt) pc
  rw [negateTrace,negateTrace,show localTrace (negateSetup y) s = localTrace (negateSetup y) t by simpa only [local_projection] using eq,pc,sp]

theorem multiply_setup_public {s t : Cpu} (y : Bool) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    multiplyTrace y s = multiplyTrace y t := by
  have access : quiet (multiplySetup y) := by
    intro i h u
    simp only [multiplySetup,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> cases y <;> rfl
  have eq := quiet_public (multiplySetup y) (by cases y <;> decide +kernel) access
    ((congrArg Cpu.ms (multiply_setup y s ls)).trans ls) ((congrArg Cpu.ms (multiply_setup y t lt)).trans lt) pc
  rw [multiplyTrace,multiplyTrace,show localTrace (multiplySetup y) s = localTrace (multiplySetup y) t by simpa only [local_projection] using eq,pc,sp]

def coordinateTrace (base : Val) (y : Bool) (s : Cpu) (neg mul : List Event) : List Event :=
  localTrace (realCode y) s ++ negateTrace y (copied y s) ++ neg ++
    multiplyTrace y (negated (negChild base y s)) ++ mul

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7500000 in
theorem coordinates_same {base : Val} {c d : Invocation base} {s t u v : Cpu} {y : Bool}
    {leftNeg leftMul rightNeg rightMul : List Event}
    (a : ConjugateReady c y s) (b : ConjugateReady d y t) (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (l : CoordinateExecution c y s u leftNeg leftMul) (r : CoordinateExecution d y t v rightNeg rightMul) :
    coordinateTrace base y s leftNeg leftMul = coordinateTrace base y t rightNeg rightMul := by
  have pc := a.pc.trans b.pc.symm
  have stack := a.sp.trans ((congrArg (·-344#64) sp).trans b.sp.symm)
  have start := real_copy_public y a.live b.live pc stack
  have copied_reg {base : Val} {c : Invocation base} {s : Cpu} (k : ConjugateReady c y s) :
      RealCopied y s (copied y s) := by
    have args := real_arguments y s k.live
    have rights := real_copy_rights (c := c) y k.sp k.live
    exact real_copied y s k.live (args.target ▸ rights.target) (args.source ▸ rights.source)
      (args.target ▸ args.source ▸ rights.distinct)
  have u := copied_reg a
  have v := copied_reg b
  have copyPC := u.pc.trans ((congrArg (·+(if y then 97#64 else 96#64)) pc).trans v.pc.symm)
  have copySP := u.stack.trans (stack.trans v.stack.symm)
  have negSetup := negate_setup_public y u.live v.live copyPC copySP
  let left := l.conjugateEntry.placed
  let right := r.conjugateEntry.placed
  have negPublic : Neg.EntryPublic (negChild base y s) (negChild base y t) := by
    refine ⟨left.pc.trans right.pc.symm,?_,?_,?_⟩
    · change inputAddr (negChild base y s) = inputAddr (negChild base y t)
      rw [show inputAddr _ = _ from congrArg Crypto.Baseline.Region.base left.source,
          show inputAddr _ = _ from congrArg Crypto.Baseline.Region.base right.source,
          workImag_shape,workImag_shape,sp]
    · change resultAddr (negChild base y s) = resultAddr (negChild base y t)
      rw [show resultAddr _ = _ from congrArg Crypto.Baseline.Region.base left.target,
          show resultAddr _ = _ from congrArg Crypto.Baseline.Region.base right.target,
          imagTemporary_shape,imagTemporary_shape,sp]
    · change stackAddr (negChild base y s) = stackAddr (negChild base y t)
      rw [show stackAddr _ = _ from congrArg Crypto.Baseline.Region.base left.link,
          show stackAddr _ = _ from congrArg Crypto.Baseline.Region.base right.link,callSlot_start,callSlot_start,sp]
  have sameNeg := Neg.public_trace l.negate r.negate left.live right.live negPublic left.pc
  have x := conjugation_result a l.conjugateEntry
  have z := conjugation_result b r.conjugateEntry
  have mulSetup := multiply_setup_public y x.live z.live (x.pc.trans z.pc.symm)
    (x.sp.trans ((congrArg (·-344#64) sp).trans z.sp.symm))
  obtain ⟨la,ls,lo⟩ := l.multiplyCall
  obtain ⟨ra,rs,ro⟩ := r.multiplyCall
  let g := l.multiplyGeometry
  let h := r.multiplyGeometry
  have sameMul : Mul.SamePublic la.cpu ra.cpu := by
    rw [ls,rs]
    refine ⟨g.pc.trans h.pc.symm,?_,?_,?_,?_,?_⟩
    · exact (congrArg Crypto.Baseline.Region.base g.link).trans
        ((show (callSlot c.cpu).base = (callSlot d.cpu).base by rw [callSlot_start,callSlot_start,sp]).trans (congrArg Crypto.Baseline.Region.base h.link).symm)
    · exact (congrArg Crypto.Baseline.Region.base g.target).trans
        ((show (workCoordinate c.cpu y).base = (workCoordinate d.cpu y).base by rw [workCoordinate,workCoordinate,scratch_shape,scratch_shape,sp]).trans
          (congrArg Crypto.Baseline.Region.base h.target).symm)
    · exact (congrArg Crypto.Baseline.Region.base g.right).trans
        ((show (temporary c.cpu).base = (temporary d.cpu).base by rw [temporary,temporary,scratch_shape,scratch_shape,sp]).trans
          (congrArg Crypto.Baseline.Region.base h.right).symm)
    · exact (congrArg Crypto.Baseline.Region.base g.left).trans (congrArg Crypto.Baseline.Region.base h.left).symm
    · exact g.returnAddress.trans h.returnAddress.symm
  rw [coordinateTrace,coordinateTrace,start,negSetup,sameNeg,mulSetup,Mul.public_trace la ra sameMul lo ro]

end Crypto.BlsPsi.X86_64.ADX
