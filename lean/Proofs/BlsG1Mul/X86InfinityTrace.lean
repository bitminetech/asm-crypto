import Proofs.BlsG1Mul.X86StandardInfinityReplay

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.Standard.X86_64 (loadLimb storeLimb load_limb store_limb copyAddress
  load_limb_access store_limb_access fillZ fill_z zeroLimb clearEax WriteWord)
open Crypto.BlsG1Double (pointRegion)
open Crypto.X86_64 (Event)
set_option maxRecDepth 18000
set_option maxHeartbeats 500000

theorem parent_trace_append (a b : List Instr) (s : Cpu) :
    parentTrace (a ++ b) s = parentTrace a s ++ parentTrace b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, parentTrace, execute, List.foldl_cons, ih]

private theorem load_observes (s : Cpu) (i : Nat) :
    Crypto.P256.PointMul.X86_64.observes s (loadLimb i) = some [⟨false,copyAddress s i,8⟩] := by
  rw [observes_eq]
  exact load_limb_access s i

private theorem store_observes (s : Cpu) (dst : GPR) (off : Val) (len : Nat) :
    Crypto.P256.PointMul.X86_64.observes s (storeLimb dst off len) =
      some [⟨true,s.regs.get dst+off,8⟩] := by
  rw [observes_eq]
  exact store_limb_access s dst off len

private theorem one_limb_trace (s : Cpu) (i : Nat) (live : s.ms = none) :
    parentTrace (copyOneLimb i) s =
      [(s.rip, loadLimb i, [⟨false,copyAddress s i,8⟩]),
       (s.rip+BitVec.ofNat 64 (if i = 0 then 3 else 4),
        storeLimb .rdx (BitVec.ofNat 64 (8 * i)) (if i = 0 then 3 else 4),
        [⟨true,s.regs.get .rdx+BitVec.ofNat 64 (8 * i),8⟩])] := by
  simp only [copyOneLimb, parentTrace, load_observes, store_observes, Option.getD_some]
  rw [load_limb _ _ live]
  simp (config := {decide := true}) [Regs.get_set_ne]

private theorem copy_one_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (ps : (⟨s.regs.get .rcx,48⟩ : Region).Valid) (pt : (⟨t.regs.get .rcx,48⟩ : Region).Valid)
    (ds : (pointRegion (s.regs.get .rdx)).Valid) (dt : (pointRegion (t.regs.get .rdx)).Valid)
    (apartS : (pointRegion (s.regs.get .rdx)).Disjoint ⟨s.regs.get .rcx,48⟩)
    (at' : (pointRegion (t.regs.get .rdx)).Disjoint ⟨t.regs.get .rcx,48⟩)
    (pc : s.rip = t.rip) (pool : s.regs.get .rcx = t.regs.get .rcx)
    (dst : s.regs.get .rdx = t.regs.get .rdx) (n : Nat) (bound : n ≤ 6) :
    parentTrace (copyOne n) s = parentTrace (copyOne n) t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have f := copy_one s ls ps ds apartS k (by omega)
    have g := copy_one t lt pt dt at' k (by omega)
    simp only [copyOne, parent_trace_append,ih (by omega),one_limb_trace _ _ f.live,one_limb_trace _ _ g.live,
      copyAddress,f.pc,g.pc,f.stable .rcx (by decide),g.stable .rcx (by decide),f.stable .rdx (by decide),
      g.stable .rdx (by decide),pc,pool,dst]

private theorem zero_limb_trace (s : Cpu) (live : s.ms = none) :
    parentTrace zeroLimb s =
      [(s.rip,storeLimb .rcx 0#64 3,[⟨true,s.regs.get .rcx,8⟩]),
       (s.rip+3#64,⟨.lea .q .rcx (fromReg .rcx 8#64),4⟩,[])] := by
  simp only [zeroLimb,parentTrace,store_observes,Option.getD_some,BitVec.add_zero]
  rw [store_limb _ _ _ _ live]
  rfl

private theorem zeros_public {a b : Authority} {s t : Cpu} (dst : Val) (ls : s.ms = none) (lt : t.ms = none)
    (zero : s.regs.get .rax = 0#64) (zero' : t.regs.get .rax = 0#64)
    (cursor : s.regs.get .rcx = dst+96#64) (cursor' : t.regs.get .rcx = dst+96#64)
    (write : ∀ i : Fin 18, WriteWord a (dst+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write' : ∀ i : Fin 18, WriteWord b (dst+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (pc : s.rip = t.rip) (n : Nat) (limit : n ≤ 6) :
    parentTrace (fillZ n) s = parentTrace (fillZ n) t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have f := (fill_z s a dst ls zero cursor write k (by omega)).1
    have g := (fill_z t b dst lt zero' cursor' write' k (by omega)).1
    simp only [fillZ,parent_trace_append,ih (by omega),zero_limb_trace _ f.live,zero_limb_trace _ g.live,
      f.pc,g.pc,f.cursor,g.cursor,pc]

theorem one_phase_public {base : Val} {s t : Cpu} (second : Bool)
    (pcS : s.rip = base + if second then 274#64 else 213#64)
    (pcT : t.rip = base + if second then 274#64 else 213#64)
    (ls : s.ms = none) (lt : t.ms = none) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    (dst : (pointRegion (s.regs.get .rsp+(if second then 192#64 else 144#64))).Valid)
    (apart : (pointRegion (s.regs.get .rsp+(if second then 192#64 else 144#64))).Disjoint ⟨oneLiteral base,48⟩) :
    parentTrace (onePhase second) s = parentTrace (onePhase second) t := by
  let x := execute (oneSetup second) s
  let y := execute (oneSetup second) t
  have sx := one_setup base s second ls pcS
  have sy := one_setup base t second lt pcT
  have code (u : Cpu) (live : u.ms = none) :
      parentTrace (oneSetup second) u =
        [(u.rip, (oneSetup second)[0]!, []),(u.rip+7#64, (oneSetup second)[1]!, [])] := by
    cases second <;>
      simp (config := {decide := true}) [oneSetup,parentTrace,observes_eq,
        Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
        step,Op.lockIllegal,Operand.locked,Cpu.stopped,live,Cpu.setRip,Cpu.setReg]
  have ppX : (⟨x.regs.get .rcx,48⟩ : Region).Valid := by rw [sx.1]; exact pool
  have ppY : (⟨y.regs.get .rcx,48⟩ : Region).Valid := by rw [sy.1]; exact pool
  have dpX : (pointRegion (x.regs.get .rdx)).Valid := by rw [sx.2.1]; exact dst
  have dpY : (pointRegion (y.regs.get .rdx)).Valid := by rw [sy.2.1, ← sp]; exact dst
  have apX : (pointRegion (x.regs.get .rdx)).Disjoint ⟨x.regs.get .rcx,48⟩ := by rw [sx.1,sx.2.1]; exact apart
  have apY : (pointRegion (y.regs.get .rdx)).Disjoint ⟨y.regs.get .rcx,48⟩ := by rw [sy.1,sy.2.1,← sp]; exact apart
  have xp : x.rip = y.rip := by rw [sx.2.2.2.1,sy.2.2.2.1,pcS,pcT]
  have p := sx.1.trans sy.1.symm
  have d : x.regs.get .rdx = y.regs.get .rdx := by rw [sx.2.1,sy.2.1,sp]
  have rest := copy_one_public sx.2.2.2.2.2 sy.2.2.2.2.2 ppX ppY dpX dpY apX apY xp p d 6 (by decide)
  rw [onePhase, parent_trace_append,parent_trace_append,code s ls,code t lt,pcS,pcT,rest]

theorem zero_phase_public {a b : Authority} {s t : Cpu}
    (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (write : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp+144#64+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write' : ∀ i : Fin 18, WriteWord b (t.regs.get .rsp+144#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    parentTrace zeroPrep s = parentTrace zeroPrep t := by
  let x := execute zeroSetup s
  let y := execute zeroSetup t
  let dst := s.regs.get .rsp+144#64
  have sx := zero_setup s ls
  have sy := zero_setup t lt
  have code (u : Cpu) (live : u.ms = none) :
      parentTrace zeroSetup u = [(u.rip,zeroSetup[0]!,[]),(u.rip+8#64,clearEax,[])] := by
    change [(u.rip,zeroSetup[0]!,[]),((step ⟨.lea .q .rcx (fromReg .rsp 240#64),8⟩ u).rip,clearEax,[])] = _
    rw [lea_reg _ _ _ _ _ live]
  have cx : x.regs.get .rcx = dst+96#64 := by rw [sx.1]; dsimp [dst]; bv_omega
  have cy : y.regs.get .rcx = dst+96#64 := by rw [sy.1]; dsimp [dst]; rw [sp]; bv_omega
  have xp : x.rip = y.rip := by rw [sx.2.2.2.1,sy.2.2.2.1,pc]
  have rest := zeros_public dst sx.2.2.2.2.2 sy.2.2.2.2.2 sx.2.1 sy.2.1 cx cy
    write (fun i => by simpa only [dst,sp] using write' i) xp 6 (by decide)
  rw [zeroPrep,parent_trace_append,parent_trace_append,code s ls,code t lt,pc,rest]

def roundInfinityTrace (s : Cpu) : List Event :=
  let a := execute (onePhase false) s
  let b := execute (onePhase true) a
  (parentTrace (onePhase false) s ++ parentTrace (onePhase true) a) ++ parentTrace zeroPrep b

theorem round_infinity_public {base : Val} {authS authT : Authority} {s t : Cpu}
    (pcS : s.rip = base + 213#64) (pcT : t.rip = base + 213#64)
    (ls : s.ms = none) (lt : t.ms = none) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    (loS : (pointRegion (s.regs.get .rsp+144#64)).Valid)
    (hiS : (pointRegion (s.regs.get .rsp+192#64)).Valid)
    (loApartS : (pointRegion (s.regs.get .rsp+144#64)).Disjoint ⟨oneLiteral base,48⟩)
    (hiApartS : (pointRegion (s.regs.get .rsp+192#64)).Disjoint ⟨oneLiteral base,48⟩)
    (writeS : ∀ i : Fin 18, WriteWord authS (s.regs.get .rsp+144#64+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (writeT : ∀ i : Fin 18, WriteWord authT (t.regs.get .rsp+144#64+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    roundInfinityTrace s = roundInfinityTrace t := by
  let a := execute (onePhase false) s
  let b := execute (onePhase false) t
  have h1 := one_phase_public false pcS pcT ls lt sp pool loS loApartS
  have loT := sp ▸ loS
  have loApartT := sp ▸ loApartS
  have factS := one_materialized base s false ls pcS pool loS loApartS
  have factT := one_materialized base t false lt pcT pool loT loApartT
  have setupS := one_setup base s false ls pcS
  have setupT := one_setup base t false lt pcT
  have spA : a.regs.get .rsp = s.regs.get .rsp := (factS.stable .rsp (by decide)).trans setupS.2.2.1
  have spB : b.regs.get .rsp = t.regs.get .rsp := (factT.stable .rsp (by decide)).trans setupT.2.2.1
  have pcA : a.rip = base + 274#64 := by
    rw [factS.pc,setupS.2.2.2.1,pcS]
    change base + 213#64 + 15#64 + 46#64 = base + 274#64
    bv_omega
  have pcB : b.rip = base + 274#64 := by
    rw [factT.pc,setupT.2.2.2.1,pcT]
    change base + 213#64 + 15#64 + 46#64 = base + 274#64
    bv_omega
  have hiA : (pointRegion (a.regs.get .rsp+192#64)).Valid := by rwa [spA]
  have hiB : (pointRegion (b.regs.get .rsp+192#64)).Valid := by rwa [spB, ← sp]
  have awayA : (pointRegion (a.regs.get .rsp+192#64)).Disjoint ⟨oneLiteral base,48⟩ := by rwa [spA]
  have awayB : (pointRegion (b.regs.get .rsp+192#64)).Disjoint ⟨oneLiteral base,48⟩ := by rwa [spB, ← sp]
  have h2 := one_phase_public true pcA pcB factS.live factT.live (spA.trans (sp.trans spB.symm)) pool hiA awayA
  have factA := one_materialized base a true factS.live pcA pool hiA awayA
  have factB := one_materialized base b true factT.live pcB pool hiB awayB
  have setupA := one_setup base a true factS.live pcA
  have setupB := one_setup base b true factT.live pcB
  let x := execute (onePhase true) a
  let y := execute (onePhase true) b
  have spX : x.regs.get .rsp = s.regs.get .rsp := (factA.stable .rsp (by decide)).trans (setupA.2.2.1.trans spA)
  have spY : y.regs.get .rsp = t.regs.get .rsp := (factB.stable .rsp (by decide)).trans (setupB.2.2.1.trans spB)
  have pcXY : x.rip = y.rip := by rw [factA.pc,factB.pc,setupA.2.2.2.1,setupB.2.2.2.1,pcA,pcB]
  have h3 := zero_phase_public pcXY factA.live factB.live (spX.trans (sp.trans spY.symm))
    (fun i => by rw [spX]; exact writeS i) (fun i => by rw [spY]; exact writeT i)
  change (parentTrace (onePhase false) s ++ parentTrace (onePhase true) a) ++ parentTrace zeroPrep x =
    (parentTrace (onePhase false) t ++ parentTrace (onePhase true) b) ++ parentTrace zeroPrep y
  rw [h1,h2,h3]

#print axioms round_infinity_public
#print axioms one_phase_public
#print axioms zero_phase_public
end Crypto.BlsG1Mul.Standard.X86_64
