import Proofs.BlsKeyCacheFill.X86Loop
namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_append parent_trace_length)
open Crypto.ChaCha20.X86_64 (execute)
set_option maxRecDepth 19000
set_option maxHeartbeats 2900000

variable {adx : Bool} {base : Val} {s b : Session adx base} {i : Nat} {t x u y : Cpu}

theorem Loop.exit_target (l : Loop s i t) : canonical (t.rip+433#64) = true := by
  rw [l.ready.pc,BitVec.add_assoc]
  exact s.target 480 (by decide)

theorem scan_public (same : Public s.cpu b.cpu) (l : Loop s i t) (r : Loop b i x)
    (hi : (request s.cpu).active i) (hj : (request b.cpu).active i)
    (tagEq : (byteView t.mem).read64 ((request s.cpu).slot i).base =
      (byteView x.mem).read64 ((request s.cpu).slot i).base) :
    scanTrace t = scanTrace x := by
  have ls := l.reached.live
  have lt := r.reached.live
  have pc := l.ready.pc.trans r.ready.pc.symm
  have a0 := lt_trans hi.2 s.res.valid.stop_small
  obtain ⟨a1,_,a2⟩ := test_effect l.ready.regs s.res.valid a0 ls l.exit_target
  rw [if_pos hi.2] at a2
  obtain ⟨a3,a4,a5,_,a6⟩ := addressed_effect l.ready.regs s.res.valid a0 hi.2 l.read ls l.exit_target
  obtain ⟨a7,_,a8⟩ := tagged_effect (addressed t) (a6.trans ls) (by
    rw [a5,l.ready.pc,BitVec.add_assoc,BitVec.add_assoc];exact s.target 165 (by decide))
  have a9 := a3.keep a7
  have d0 := lt_trans hj.2 b.res.valid.stop_small
  obtain ⟨d1,_,d2⟩ := test_effect r.ready.regs b.res.valid d0 lt r.exit_target
  rw [if_pos hj.2] at d2
  obtain ⟨d3,d4,d5,_,d6⟩ := addressed_effect r.ready.regs b.res.valid d0 hj.2 r.read lt r.exit_target
  obtain ⟨d7,_,d8⟩ := tagged_effect (addressed x) (d6.trans lt) (by
    rw [d5,r.ready.pc,BitVec.add_assoc,BitVec.add_assoc];exact b.target 165 (by decide))
  have d9 := d3.keep d7
  have tagSame : tag (addressed t) = tag (addressed x) := by
    rw [tag,tag,a3.entry,d3.entry,a4,d4,byteView_read64,byteView_read64,←same.layout,tagEq]
  have addr := address_public (a1.live.trans ls) (d1.live.trans lt)
    (by rw [a2,d2,pc]) (by rw [a1.cache,d1.cache,l.ready.regs.cache,r.ready.regs.cache,same.layout])
  have status := status_public (a6.trans ls) (d6.trans lt)
    (by rw [a5,d5,pc]) (by rw [a3.entry,d3.entry,same.layout])
  have cmp := comparison_public (a7.live.trans (a6.trans ls)) (d7.live.trans (d6.trans lt))
    (by rw [a8,d8,tagSame,a5,d5,pc]) (by rw [a9.key,d9.key,same.layout])
    (by rw [a9.entry,d9.entry,same.layout])
  rw [scanTrace,scanTrace,end_public ls lt pc,locate_bytes,parent_trace_append,parent_trace_append,
    addr,show execute addresses (tested t) = addressed t from rfl,
    show execute addresses (tested x) = addressed x from rfl,status,tagSame,cmp]

def roundBound (adx : Bool) := BlsKeyValidatePoint.X86_64.instructionBound adx + 118

theorem round_pair (same : Public s.cpu b.cpu) (l : Loop s i t) (r : Loop b i x)
    (hi : (request s.cpu).active i) :
    ∃ e u y, s.path t e u ∧ b.path x e y ∧ e.length ≤ roundBound adx ∧
      Loop s (i+1) u ∧ Loop b (i+1) y := by
  have hj : (request b.cpu).active i := by rw [←same.layout];exact hi
  have cur := r.ready.cursor
  rw [←same.layout] at cur
  obtain ⟨key,tagEq,hit⟩ := same.inputs.current s.res.valid hi l.ready.cursor cur
  obtain ⟨q,_⟩ := l.lookup hi
  obtain ⟨z,_⟩ := r.lookup hj
  have ctrl : (scan t).rip = (scan x).rip := by
    rw [q.pc,z.pc,←same.layout]
    simp only [hit]
  have eq := scan_public same l r hi hj tagEq
  have ls := (l.at_scan hi).live
  have lt := (r.at_scan hj).live
  have k : (request s.cpu).keyAt (byteView (scan t).mem) i = (request b.cpu).keyAt (byteView (scan x).mem) i := by
    rw [q.memory,z.memory,←same.layout,key]
  have h : ((request s.cpu).entryAt (byteView t.mem) i).hit ((request s.cpu).keyAt (byteView t.mem) i) ↔
      ((request b.cpu).entryAt (byteView x.mem) i).hit ((request b.cpu).keyAt (byteView x.mem) i) := by
    rw [←same.layout];exact hit
  have bound := scan_bound t
  have len (a : Cpu) : (parentTrace iterate a).length = 2 := by rw [parent_trace_length];decide +kernel
  by_cases yes : ((request s.cpu).entryAt (byteView t.mem) i).hit ((request s.cpu).keyAt (byteView t.mem) i)
  · obtain ⟨a,p⟩ := l.hit hi yes
    obtain ⟨d,f⟩ := r.hit hj (h.mp yes)
    refine ⟨_,_,_,a,?_,?_,p,f⟩
    · rw [eq,next_public ls lt ctrl];exact d
    · rw [List.length_append,len,roundBound];omega
  · have no := mt h.mpr yes
    obtain ⟨a,p⟩ := l.open_call hi yes
    obtain ⟨d,f⟩ := r.open_call hj no
    obtain ⟨e,u,y,pa,pb,n,v,w⟩ := validate_pair same hi k p f
    obtain ⟨left,one,lp,ll⟩ := l.close_call hi yes v (a.append pa)
    obtain ⟨right,both,rp,rl⟩ := r.close_call hj no w (d.append pb)
    obtain ⟨launchEq,count⟩ := launch_public ls lt ctrl (by
      rw [q.stack,z.stack,l.reached.stack,r.reached.stack,same.stack])
    have va := v.result
    have wb := w.result
    have room := s.space hi
    have ceq := store_public (va.live.trans ls) (wb.live.trans lt)
      (by rw [va.pc,BitVec.add_assoc];exact s.target 465 (by decide))
      (by rw [wb.pc,BitVec.add_assoc];exact b.target 465 (by decide)) (va.pc.trans wb.pc.symm)
      (by rw [va.slot.entry,wb.slot.entry,same.layout]) (by rw [va.slot.key,wb.slot.key,same.layout])
      (by rw [va.stack,wb.stack];simp only [layoutAt,same.stack])
      (by rw [va.status,wb.status,k])
      (by rw [va.slot.entry,va.slot.key];exact room.key)
      (by rw [va.slot.entry,va.stack];exact room.point)
    refine ⟨_,_,_,(a.append pa).append left,?_,?_,one,both⟩
    · rw [eq,launchEq,ceq,next_public ll rl (lp.trans rp.symm)]
      exact (d.append pb).append right
    · have zBound := store_bound u
      simp only [List.length_append,len,roundBound]
      omega

end Crypto.BlsKeyCacheFill.X86_64
