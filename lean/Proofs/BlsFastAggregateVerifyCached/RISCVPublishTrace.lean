import Proofs.BlsFastAggregateVerifyCached.RISCVPublishReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish

open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants runDecoded observations_length)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.BlsCoreVerifyPoint.RISCV64 (cycleEvents cycle_effect prefix_facts Grants
  word_copy_grants copyCycle Chunk scalar block_public cycle_length)
open Crypto.BlsKeyCacheFill (Word Buffers)
open Crypto.BlsKeyCacheFill.RISCV64 (keyStart)
open Crypto.X25519.Invert.RISCV64 (execute)

open Crypto.AES128CTR.RISCV64 (public_fragment public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow)
variable {s t : CPU}

theorem keyStart_public (pc : s.pc = t.pc) :
    observations prepareKey s = observations prepareKey t :=
  (public_fragment (ops := prepareKey) (known := []) (selected := []) (by decide +kernel) ⟨pc,by simp⟩).1

theorem pointStart_public (pc : s.pc = t.pc) :
    observations preparePoint s = observations preparePoint t :=
  (public_fragment (ops := preparePoint) (known := []) (selected := []) (by decide +kernel) ⟨pc,by simp⟩).1

theorem branch_public (pc : s.pc = t.pc) :
    observations testResult s = observations testResult t := by
  change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
  rw [pc]

theorem finish_public (ok : Bool) (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5) :
    observations (finish ok) s = observations (finish ok) t := by
  have same : PublicFlow [26#5] s t := ⟨pc,by simpa using entry⟩
  exact public_final_fetch (ops := (finish ok).take 2)
    (last := scalar (.jump (if ok then 10 else 80)) 2)
    (by cases ok <;> decide +kernel) same (by intro; rfl)

theorem key_public (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5)
    (key : s.reg 25#5 = t.reg 25#5) (buf : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6) :
    keyTrace s = keyTrace t := by
  obtain ⟨_,_,p,a,b,c,_⟩ := key_head s
  obtain ⟨_,_,q,d,e,f,_⟩ := key_head t
  have m := block_public .one (s := execute keyStart s) (t := execute keyStart t) c f
    (by rw [p,q,pc]) (by rw [a,d,key]) (by rw [b,e,entry]) 6 le_rfl
  have l := (key_move s buf).2.2.1
  have r := (key_move t (by rw [←entry,←key];exact buf)).2.2.1
  rw [keyTrace,keyTrace,keyStart_public pc,m,branch_public (s := keyMove s) (t := keyMove t) (by rw [l,r,pc])]

theorem point_public (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5)
    (sp : s.reg 2#5 = t.reg 2#5) (buf : Buffers (s.reg 26#5+56#64) (s.reg 2#5 + 144#64) 12) :
    pointTrace s = pointTrace t := by
  obtain ⟨_,_,p,a,b,c,_⟩ := point_head s
  obtain ⟨_,_,q,d,e,f,_⟩ := point_head t
  have m := block_public .generator (s := execute pointStart s) (t := execute pointStart t) c f
    (by rw [p,q,pc]) (by rw [a,d,sp]) (by rw [b,e,entry]) 12 le_rfl
  obtain ⟨l,_,h,_⟩ := point_move s buf
  obtain ⟨r,_,g,_⟩ := point_move t (by rw [←entry,←sp];exact buf)
  rw [pointTrace,pointTrace,pointStart_public pc,m,finish_public true (s := pointMove s) (t := pointMove t)
    (by rw [h,g,pc]) (by rw [l.entry,r.entry,entry])]

theorem store_public (pc : s.pc = t.pc) (entry : s.reg 26#5 = t.reg 26#5)
    (key : s.reg 25#5 = t.reg 25#5) (sp : s.reg 2#5 = t.reg 2#5) (status : s.reg 10#5 = t.reg 10#5)
    (buf : Buffers (s.reg 26#5+8#64) (s.reg 25#5) 6)
    (point : Buffers (s.reg 26#5+56#64) (s.reg 2#5 + 144#64) 12) : commitTrace s = commitTrace t := by
  obtain ⟨a,_,p⟩ := key_step s buf
  obtain ⟨b,_,q⟩ := key_step t (by rw [←entry,←key];exact buf)
  have eq : (taggedKey s).pc = (taggedKey t).pc := by rw [p,q,pc,status]
  have dst := a.entry.trans (entry.trans b.entry.symm)
  rw [commitTrace,commitTrace,key_public pc entry key buf,status]
  split
  · rw [point_public eq dst (a.stack.trans (sp.trans b.stack.symm)) (by rw [a.entry,a.stack];exact point)]
  · rw [finish_public false eq dst]

theorem store_bound (s : CPU) : (commitTrace s).length ≤ 119 := by
  unfold commitTrace
  split <;> simp only [pointTrace,keyTrace,List.length_append,observations_length,cycle_length] <;> decide +kernel

#print axioms keyStart_public
#print axioms pointStart_public
#print axioms branch_public
#print axioms finish_public
#print axioms key_public
#print axioms point_public
#print axioms store_public
#print axioms store_bound

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish
