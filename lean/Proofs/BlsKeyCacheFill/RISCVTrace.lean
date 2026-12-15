import Proofs.BlsKeyCacheFill.RISCVEvents
namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute observations)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {s t : CPU} {r : Request} {i : Nat}

theorem comparison_public (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5)
    (key : s.reg 25#5 = t.reg 25#5) (n : Nat) (bound : n ≤ 6) :
    comparisonEvents s n = comparisonEvents t n := by
  induction n with
  | zero => exact compareStart_public pc
  | succ n ih =>
    obtain ⟨_,l⟩ := comparison_effect s n (by omega)
    obtain ⟨_,k⟩ := comparison_effect t n (by omega)
    rw [comparisonEvents,comparisonEvents,ih (by omega),compareWord_public (s := comparisonPrefix s n)
      (t := comparisonPrefix t n) (by rw [l.atPC,k.atPC,pc]) (by rw [l.lhs,k.lhs,entry])
      (by rw [l.rhs,k.rhs,key])]

theorem compare_public (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5)
    (key : s.reg 25#5 = t.reg 25#5) : compareTrace s = compareTrace t := by
  rw [compareTrace,compareTrace,comparison_public pc entry key 6 le_rfl,
    compareEnd_public (s := comparison s) (t := comparison t) (by rw [(compare_all s).atPC,(compare_all t).atPC,pc])]

theorem scan_public (v : r.Valid) (hi : r.active i) (a : Registers r i s) (d : Registers r i t)
    (left : Request.read s.mem r.args = r) (right : Request.read t.mem r.args = r)
    (pc : s.pc = t.pc) (eq : s.mem.read64 (r.slot i).base = t.mem.read64 (r.slot i).base) :
    scanTrace s = scanTrace t := by
  have small := lt_trans hi.2 v.stop_small
  obtain ⟨h,_,p⟩ := test_effect a v small
  obtain ⟨k,_,q⟩ := test_effect d v small
  obtain ⟨z,m,b,_⟩ := addressed_effect a v small hi.2 left
  obtain ⟨w,n,c,_⟩ := addressed_effect d v small hi.2 right
  have tagEq : tag (addressed s) = tag (addressed t) := by rw [tag,tag,z.entry,w.entry,m,n,eq]
  obtain ⟨l,_,u⟩ := tagged_effect (addressed s)
  obtain ⟨j,_,y⟩ := tagged_effect (addressed t)
  have x := z.keep l
  have e := w.keep j
  have addr := addresses_public (s := tested s) (t := tested t) (by rw [p,q,pc])
    (by rw [h.cache,k.cache,a.cache,d.cache])
  have gate := statusGate_public (s := addressed s) (t := addressed t) (by rw [b,c,pc])
    (by rw [z.entry,w.entry])
  have cmp := compare_public (s := tagged (addressed s)) (t := tagged (addressed t))
    (by rw [u,y,tagEq,b,c,pc]) (by rw [x.entry,e.entry]) (by rw [x.key,e.key])
  rw [scanTrace,scanTrace,checkEnd_public pc,locate_bytes,obs_append,obs_append,addr,
    show execute addresses (tested s) = addressed s from rfl,
    show execute addresses (tested t) = addressed t from rfl,gate,tagEq,cmp]

theorem scan_bound (s : CPU) : (scanTrace s).length ≤ 64 := by
  have n (v : CPU) (j : Nat) : (comparisonEvents v j).length = 4 + 8*j := by
    induction j with
    | zero => rw [comparisonEvents,ops_length];decide +kernel
    | succ j ih =>
      rw [comparisonEvents,List.length_append,ih,ops_length,show compareWord.length = 8 by decide +kernel]
      omega
  unfold scanTrace
  split <;> simp only [compareTrace,List.length_append,List.length_nil,ops_length,n] <;> decide +kernel

theorem key_public (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5)
    (key : s.reg 25#5 = t.reg 25#5) (buf : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6) :
    keyTrace s = keyTrace t := by
  obtain ⟨_,_,p,a,b,c,_⟩ := key_head s
  obtain ⟨_,_,q,d,e,f,_⟩ := key_head t
  have m := block_public false (s := execute keyStart s) (t := execute keyStart t)
    (by rw [p,q,pc]) (by rw [b,e,entry]) (by rw [a,d,key]) c f 6 le_rfl
  have l := (key_move s buf).2.2.1
  have r := (key_move t (by rw [←entry,←key];exact buf)).2.2.1
  rw [keyTrace,keyTrace,keyStart_public pc,m,branch_public (s := keyMove s) (t := keyMove t) (by rw [l,r,pc])]

theorem point_public (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5)
    (sp : s.reg 2#5 = t.reg 2#5) (buf : Buffers (s.reg 26#5+56#64) (s.reg 2#5) 12) :
    pointTrace s = pointTrace t := by
  obtain ⟨_,_,p,a,b,c,_⟩ := point_head s
  obtain ⟨_,_,q,d,e,f,_⟩ := point_head t
  have m := block_public true (s := execute pointStart s) (t := execute pointStart t)
    (by rw [p,q,pc]) (by rw [b,e,entry]) (by rw [a,d,sp]) c f 12 le_rfl
  obtain ⟨l,_,h,_⟩ := point_move s buf
  obtain ⟨r,_,g,_⟩ := point_move t (by rw [←entry,←sp];exact buf)
  rw [pointTrace,pointTrace,pointStart_public pc,m,validEntry_public (s := pointMove s) (t := pointMove t)
    (by rw [h,g,pc]) (by rw [l.entry,r.entry,entry])]

theorem store_public (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5)
    (key : s.reg 25#5 = t.reg 25#5) (sp : s.reg 2#5 = t.reg 2#5) (status : s.reg 10#5 = t.reg 10#5)
    (buf : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6)
    (point : Buffers (s.reg 26#5+56#64) (s.reg 2#5) 12) : commitTrace s = commitTrace t := by
  obtain ⟨a,_,p⟩ := key_step s buf
  obtain ⟨b,_,q⟩ := key_step t (by rw [←entry,←key];exact buf)
  have eq : (taggedKey s).pc = (taggedKey t).pc := by rw [p,q,pc,status]
  have dst := a.entry.trans (entry.trans b.entry.symm)
  rw [commitTrace,commitTrace,key_public pc entry key buf,status]
  split
  · rw [point_public eq dst (a.stack.trans (sp.trans b.stack.symm)) (by rw [a.entry,a.stack];exact point)]
  · rw [invalidEntry_public eq dst]

theorem store_bound (s : CPU) : (commitTrace s).length ≤ 119 := by
  unfold commitTrace
  split <;> simp only [pointTrace,keyTrace,List.length_append,ops_length,block_length] <;> decide +kernel

end Crypto.BlsKeyCacheFill.RISCV64
