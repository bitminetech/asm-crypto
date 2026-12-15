import Proofs.BlsKeyCacheFill.RISCVLoop
namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {s b : Session} {i : Nat} {t x u y : Position}

def roundBound := BlsKeyValidatePoint.RISCV64.instructionBound + 188

theorem round_pair (same : Public s.origin b.origin) (l : Loop s i t) (r : Loop b i x)
    (hi : (request s.origin).active i) :
    ∃ e u y, Route s t e u ∧ Route b x e y ∧ e.length ≤ roundBound ∧
      Loop s (i+1) u ∧ Loop b (i+1) y := by
  have pc : s.cpu.pc = b.cpu.pc := same.pc
  have hj : (request b.origin).active i := by rw [←same.layout];exact hi
  have cur := r.ready.cursor
  rw [←same.layout] at cur
  obtain ⟨key,tagEq,hit⟩ := same.inputs.current s.valid hi l.ready.cursor cur
  have q := (l.lookup hi).1
  have z := (r.lookup hj).1
  have ctrl : (scan (localCPU s t)).pc = (scan (localCPU b x)).pc := by
    rw [q.pc,z.pc,←same.layout,pc]
    simp only [hit]
  have eq := scan_public s.valid hi l.ready.regs
    (t := localCPU b x) (by rw [same.layout];exact r.ready.regs)
    l.read (by rw [same.layout];exact r.read) (by rw [l.ready.pc,r.ready.pc,pc]) tagEq
  have k : (request s.origin).keyAt (scan (localCPU s t)).mem i =
      (request b.origin).keyAt (scan (localCPU b x)).mem i := by
    rw [q.memory,z.memory,←same.layout,key]
  have h : ((request s.origin).entryAt (localCPU s t).mem i).hit ((request s.origin).keyAt (localCPU s t).mem i) ↔
      ((request b.origin).entryAt (localCPU b x).mem i).hit ((request b.origin).keyAt (localCPU b x).mem i) := by
    rw [←same.layout];exact hit
  have bound := scan_bound (localCPU s t)
  have len (a : CPU) : (observations iterate a).length = 2 := by rw [ops_length];decide +kernel
  by_cases yes : ((request s.origin).entryAt (localCPU s t).mem i).hit ((request s.origin).keyAt (localCPU s t).mem i)
  · obtain ⟨_,a,p⟩ := l.hit hi yes
    obtain ⟨_,d,f⟩ := r.hit hj (h.mp yes)
    refine ⟨_,_,_,a,?_,?_,p,f⟩
    · rw [hitTrace,eq,iterate_public ctrl];exact d
    · rw [hitTrace,List.length_append,len,roundBound];omega
  · have no := mt h.mpr yes
    obtain ⟨_,a,p⟩ := l.open_call hi yes
    obtain ⟨_,d,f⟩ := r.open_call hj no
    obtain ⟨e,u,y,pa,pb,n,v,w⟩ := validate_pair same hi k p f
    obtain ⟨_,left,one,lp⟩ := l.close_call hi yes v (a.append pa)
    obtain ⟨_,right,both,rp⟩ := r.close_call hj no w (d.append pb)
    obtain ⟨launchEq,count⟩ := launch_public ctrl
    have va := v.result
    have wb := w.result
    have room := s.space hi
    have ceq := store_public (s := localCPU s u) (t := localCPU b y)
      (by rw [va.pc,wb.pc,pc])
      (by rw [va.slot.entry,wb.slot.entry,same.layout]) (by rw [va.slot.key,wb.slot.key,same.layout])
      (by rw [va.stack,wb.stack];simp only [layoutAt,same.stack])
      (by rw [va.status,wb.status,k])
      (by rw [va.slot.entry,va.slot.key];exact room.key)
      (by rw [va.slot.entry,va.stack];exact room.point)
    refine ⟨_,_,_,(a.append pa).append left,?_,?_,one,both⟩
    · rw [callTrace,writeTrace,eq,launchEq,ceq,iterate_public (lp.trans ((congrArg (·+214#64) pc).trans rp.symm))]
      exact (d.append pb).append right
    · have zBound := store_bound (localCPU s u)
      simp only [callTrace,writeTrace,List.length_append,len,roundBound]
      omega

end Crypto.BlsKeyCacheFill.RISCV64
