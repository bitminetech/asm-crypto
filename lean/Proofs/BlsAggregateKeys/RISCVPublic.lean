import Proofs.BlsAggregateKeys.RISCVBoundary
import Proofs.BlsG1Mul.RISCVStandardCopyTrace

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG1Mul.Standard.RISCV64 (roundCopy copyPrefix copy_public)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

theorem block_public (xy : Bool) {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 30#5 = t.reg 30#5) (src : s.reg 29#5 = t.reg 29#5)
    (countS : s.reg 7#5 = BitVec.ofNat 64 (limbs xy)) (countT : t.reg 7#5 = BitVec.ofNat 64 (limbs xy))
    (n : Nat) (bound : n ≤ limbs xy) : blockTrace s n = blockTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ps := copy_prefix_registers xy s countS n (by omega)
    have pt := copy_prefix_registers xy t countT n (by omega)
    have samepc : (copyPrefix s n).pc = (copyPrefix t n).pc := by rw [ps.pc, pt.pc, pc]
    have samedst := ps.dest.trans (congrArg (fun p => p + BitVec.ofNat 64 (8 * n)) dst |>.trans pt.dest.symm)
    have samesrc := ps.source.trans (congrArg (fun p => p + BitVec.ofNat 64 (8 * n)) src |>.trans pt.source.symm)
    change blockTrace s n ++ observations roundCopy (copyPrefix s n) =
      blockTrace t n ++ observations roundCopy (copyPrefix t n)
    rw [ih (by omega), copy_public samepc samedst samesrc]


theorem ops_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => simp only [observations,List.length_cons,ih]

theorem block_length (s : CPU) (n : Nat) : (blockTrace s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blockTrace,List.length_append,ops_length,ih,Nat.mul_succ,show roundCopy.length = 6 by decide +kernel]

theorem zero_public {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 30#5 = t.reg 30#5) (a : s.reg 7#5 = 6#64) (b : t.reg 7#5 = 6#64)
    (n : Nat) (bound : n ≤ 6) :
    zeroTrace s n = zeroTrace t n ∧ (zeroTrace s n).length = 4*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨eq,len⟩ := ih (by omega)
    have x := clear_effect s a n (by omega)
    have y := clear_effect t b n (by omega)
    have pp : (cleared s n).pc = (cleared t n).pc := by rw [x.pc,y.pc,pc]
    have dd : (cleared s n).reg 30 = (cleared t n).reg 30 := by rw [x.target,y.target];exact congrArg (· + BitVec.ofNat 64 (8*n)) dst
    have step : observations zeroRound (cleared s n) = observations zeroRound (cleared t n) := by
      have z := fragment_public (fragments s).2.2.2.2.2.2.1 pp
      rw [writeZ_bytes] at z
      apply z
      change [Access.write ((cleared s n).reg 30 + 0#64) .double] =
        [Access.write ((cleared t n).reg 30 + 0#64) .double]
      rw [dd]
    rw [zeroTrace,zeroTrace,List.length_append,len,ops_length,eq,step,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

theorem initXTrace_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    initXTrace s = initXTrace t ∧ (initXTrace s).length = 42 ∧
    (initX s).pc = (initX t).pc ∧ (initX s).reg 2 = (initX t).reg 2 := by
  have h := fragment_public (fragments s).2.1 pc (by
    simp (config := {decide := true}) [setX_bytes,startX,startY,startZ,firstKey,dataEvents,Op.accesses,
      scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses])
  obtain ⟨rs,ds,_,ss,ps,ns,_⟩ := first_start s
  obtain ⟨rt,dt,_,st,pt,nt,_⟩ := first_start t
  have start : (execute setX s).pc = (execute setX t).pc := by rw [ps,pt,pc]
  have eq := block_public false start (by rw [ds,dt,sp]) (by rw [rs,rt,pc]) ns nt 6 (by decide)
  have x := copy_prefix_registers false _ ns 6 (by decide)
  have y := copy_prefix_registers false _ nt 6 (by decide)
  have xs := x.frame 2 (by decide) (by decide) (by decide) (by decide)
  have ys := y.frame 2 (by decide) (by decide) (by decide) (by decide)
  refine ⟨by rw [initXTrace,initXTrace,h,eq],?_,?_,?_⟩
  · rw [initXTrace,List.length_append,ops_length,block_length,show setX.length = 6 by decide +kernel]
  · change (copyPrefix (execute setX s) 6).pc = (copyPrefix (execute setX t) 6).pc
    rw [x.pc,y.pc,start]
  · exact (xs.trans ss).trans (sp.trans (ys.trans st).symm)

theorem initYTrace_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    initYTrace s = initYTrace t ∧ (initYTrace s).length = 41 ∧
    (initY s).pc = (initY t).pc ∧ (initY s).reg 2 = (initY t).reg 2 := by
  have h := fragment_public (fragments s).2.2.2.1 pc (by
    simp (config := {decide := true}) [setY_bytes,startX,startY,startZ,firstKey,dataEvents,Op.accesses,
      scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses])
  obtain ⟨rs,ds,_,ss,ps,ns,_⟩ := second_start s
  obtain ⟨rt,dt,_,st,pt,nt,_⟩ := second_start t
  have start : (execute setY s).pc = (execute setY t).pc := by rw [ps,pt,pc]
  have eq := block_public false start (by rw [ds,dt,sp]) (by rw [rs,rt,pc]) ns nt 6 (by decide)
  have x := copy_prefix_registers false _ ns 6 (by decide)
  have y := copy_prefix_registers false _ nt 6 (by decide)
  have xs := x.frame 2 (by decide) (by decide) (by decide) (by decide)
  have ys := y.frame 2 (by decide) (by decide) (by decide) (by decide)
  refine ⟨by rw [initYTrace,initYTrace,h,eq],?_,?_,?_⟩
  · rw [initYTrace,List.length_append,ops_length,block_length,show setY.length = 5 by decide +kernel]
  · change (copyPrefix (execute setY s) 6).pc = (copyPrefix (execute setY t) 6).pc
    rw [x.pc,y.pc,start]
  · exact (xs.trans ss).trans (sp.trans (ys.trans st).symm)

theorem writtenTrace_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) (out : s.reg 18#5 = t.reg 18#5) :
    writtenTrace s = writtenTrace t ∧ (writtenTrace s).length = 111 ∧
    (written s).pc = (written t).pc ∧ (written s).reg 2 = (written t).reg 2 := by
  have h := fragment_public (fragments s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pc (by
    simp (config := {decide := true}) [commitArgs_bytes,startX,startY,startZ,firstKey,dataEvents,Op.accesses,
      scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses])
  obtain ⟨rs,ds,_,ss,ps,ns,_⟩ := output_start s
  obtain ⟨rt,dt,_,st,pt,nt,_⟩ := output_start t
  have start : (execute commitArgs s).pc = (execute commitArgs t).pc := by rw [ps,pt,pc]
  have eq := block_public true start (by rw [ds,dt,out]) (by rw [rs,rt,sp]) ns nt 18 (by decide)
  have x := copy_prefix_registers true _ ns 18 (by decide)
  have y := copy_prefix_registers true _ nt 18 (by decide)
  have xs := x.frame 2 (by decide) (by decide) (by decide) (by decide)
  have ys := y.frame 2 (by decide) (by decide) (by decide) (by decide)
  refine ⟨by rw [writtenTrace,writtenTrace,h,eq],?_,?_,?_⟩
  · rw [writtenTrace,List.length_append,ops_length,block_length,show commitArgs.length = 3 by decide +kernel]
  · change (copyPrefix (execute commitArgs s) 18).pc = (copyPrefix (execute commitArgs t) 18).pc
    rw [x.pc,y.pc,start]
  · exact (xs.trans ss).trans (sp.trans (ys.trans st).symm)


theorem initTrace_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    initTrace s = initTrace t ∧ (initTrace s).length = 109 := by
  obtain ⟨x,lx,px,sx⟩ := initXTrace_public pc sp
  obtain ⟨y,ly,py,sy⟩ := initYTrace_public px sx
  have z := fragment_public (fragments s).2.2.2.2.2.1 py (by
    simp (config := {decide := true}) [setZ_bytes,startX,startY,startZ,firstKey,dataEvents,Op.accesses,
      scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses])
  obtain ⟨ds,_,_,ps,ns,_⟩ := clear_start (initY (initX s))
  obtain ⟨dt,_,_,pt,nt,_⟩ := clear_start (initY (initX t))
  have start : (execute setZ (initY (initX s))).pc = (execute setZ (initY (initX t))).pc :=
    by rw [ps,pt,py]
  obtain ⟨eq,len⟩ := zero_public start (by rw [ds,dt];exact congrArg (· + 96#64) sy) ns nt 6 (by decide)
  constructor
  · rw [initTrace,initTrace,initZTrace,initZTrace,x,y,z,eq]
  · rw [initTrace,List.length_append,List.length_append,lx,ly,initZTrace,List.length_append,len,ops_length,show setZ.length = 2 by decide +kernel]

end Crypto.BlsAggregateKeys.RISCV64
