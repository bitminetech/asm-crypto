import Proofs.BlsG1Mul.X86ADXFinishPhase

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsG1Mul.Standard.X86_64 (workspace_regions_valid workspace_regions_inside childWorkspace)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open EthLib.Cryptography.Bls (G1 Fp)
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

def capturedState (s : Cpu) := execute capture s
def seededState (s : Cpu) := execute seedCounter (execute (boundaryInfinityCode .entry) (capturedState s))

structure CaptureResources (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  code : loaded instructions base s
  codeAccess : CodeAuthority instructions base auth
  savedValid : (entrySaved s).Valid
  savedWrite : ∀ addr, (entrySaved s).Contains addr → canonical addr = true ∧ auth.writable addr
  round : RoundResources base auth (capturedState s)

structure Seeded (base : Val) (auth : Authority) (s t : Cpu) : Prop where
  pc : t.rip = base+196#64
  live : t.ms = none
  stack : t.regs.get .rsp = activeStack s
  point : t.regs.get .rbp = s.regs.get .rdi
  scalar : t.regs.get .r13 = s.regs.get .rsi
  output : t.regs.get .rbx = s.regs.get .rdx
  counter : t.regs.get .r12 = 255#64
  zero : pointValue (byteView t.mem) (t.regs.get .rsp) = coordinates (G1.zero : G1 Fp)
  res : RoundResources base auth t
  frame : ∀ p, ¬(childWorkspace (activeStack s)).Contains p →
    (byteView t.mem).cells p = (byteView (capturedState s).mem).cells p

theorem entry_infinity_access {base : Val} {auth : Authority} {s : Cpu} (r : RoundResources base auth s) :
    (⟨oneLiteral base,48⟩ : Region).Valid ∧
    (pointRegion (s.regs.get .rsp)).Valid ∧ (pointRegion (s.regs.get .rsp+48#64)).Valid ∧
    (pointRegion (s.regs.get .rsp)).Disjoint ⟨oneLiteral base,48⟩ ∧
    (pointRegion (s.regs.get .rsp+48#64)).Disjoint ⟨oneLiteral base,48⟩ ∧
    (∀ i : Fin 6, ReadWord auth (oneLiteral base+BitVec.ofNat 64 (8*(i.val : Nat)))) ∧
    (∀ i : Fin 18, WriteWord auth (s.regs.get .rsp+BitVec.ofNat 64 (8*(i.val : Nat)))) := by
  obtain ⟨poolV,_,_,_,_,read,_⟩ := infinity_access base r
  have same := one_literal_is_child_pool base
  have loV := (workspace_regions_valid _ r.work.valid).2.2.2.1
  have loI := (workspace_regions_inside _ r.work.valid).2.2.2.1
  have shape : pointRegion (s.regs.get .rsp+48#64) = slice (childWorkspace (s.regs.get .rsp)) 1440 144 := by
    unfold pointRegion slice childWorkspace
    congr 1
    bv_omega
  have hiV : (pointRegion (s.regs.get .rsp+48#64)).Valid := by
    rw [shape]; exact slice_valid _ _ _ r.work.valid (by decide : 1440+144 ≤ 1824) (by decide)
  have hiI (p) (h : (pointRegion (s.regs.get .rsp+48#64)).Contains p) :
      (childWorkspace (s.regs.get .rsp)).Contains p := by
    rw [shape] at h
    exact slice_inside _ _ _ r.work.valid (by decide : 1440+144 ≤ 1824) (by decide) p h
  refine ⟨poolV,loV,hiV,fun p h => r.addPool.oneOutside p (same.symm ▸ h.2) (loI p h.1),
    fun p h => r.addPool.oneOutside p (same.symm ▸ h.2) (hiI p h.1),read,?_⟩
  intro i j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  apply r.work.write
  apply loI
  exact caller_region_contains_offset _ loV _ (by change 8 * (i.val : Nat)+j < 144; have := i.isLt; omega)

theorem entry_replay {base : Val} {a : Authority} (s : Cpu) (r : CaptureResources base a s) :
    let u := capturedState s
    let v := execute (boundaryInfinityCode .entry) u
    LinkedReplay (family base) a s
      ((Crypto.BlsG1Mul.Standard.X86_64.parentTrace capture s ++
        Crypto.BlsG1Mul.Standard.X86_64.parentTrace (boundaryInfinityCode .entry) u) ++
        Crypto.BlsG1Mul.Standard.X86_64.parentTrace seedCounter v) (seededState s) ∧
      Seeded base a s (seededState s) := by
  let u := capturedState s
  let v := execute (boundaryInfinityCode .entry) u
  let w := seededState s
  have cap := capture_effect s r.live
  have hcap := capture_replay s r.pc r.live r.code r.codeAccess r.savedValid r.savedWrite
  have uPC : u.rip = base + 26#64 := by rw [show u.rip = _ from cap.pc,r.pc]
  obtain ⟨pool,lo,hi,away,apart,read,write⟩ := entry_infinity_access r.round
  have dst : u.regs.get .rsp = u.regs.get .rsp+boundaryDestination .entry := by simp [boundaryDestination]
  obtain ⟨hzero,facts⟩ := infinity_replay u .entry uPC cap.live r.round.code r.round.codeAccess
    pool dst lo hi away apart read write
  have literal := r.round.addPool.one
  have eq : (Crypto.BlsG1Add.Standard.X86_64.ADX.oneRegion (addBase base)).base =
      Crypto.BlsG1Mul.Standard.X86_64.oneLiteral base := by
    change base + BitVec.ofInt 64 Crypto.BlsG1MulProfileImage.x86ADXAddDelta + 67528#64 = base + 63304#64
    rw [BitVec.add_assoc]
    rfl
  rw [eq] at literal
  have loc : (pointRegion (u.regs.get .rsp+boundaryDestination .entry)).Valid := dst ▸ lo
  have value := @boundary_infinity_value base .entry u v facts loc literal
  have frame (addr : Val) (away : ¬(childWorkspace (u.regs.get .rsp)).Contains addr) :
      (byteView v.mem).cells addr = (byteView u.mem).cells addr :=
    @boundary_infinity_frame base .entry u v facts loc addr
      (fun hit => away ((workspace_regions_inside _ r.round.work.valid).2.2.2.1 addr (dst.symm ▸ hit)))
  have vSP := facts.stable .rsp (by decide) (by decide) (by decide)
  have vPt := facts.stable .rbp (by decide) (by decide) (by decide)
  have vSc := facts.stable .r13 (by decide) (by decide) (by decide)
  have hrv := resources_move r.round vSP vPt vSc frame
  have hseed := seed_replay v facts.pc facts.live hrv.code hrv.codeAccess
  have seed : w = {v with regs := v.regs.set .r12 255#64, rip := v.rip+6#64} :=
    seed_counter_state v facts.live
  have wSP : w.regs.get .rsp = v.regs.get .rsp := by rw [seed]; exact Regs.get_set_ne _ .r12 .rsp _ (by decide)
  have wPt : w.regs.get .rbp = v.regs.get .rbp := by rw [seed]; exact Regs.get_set_ne _ .r12 .rbp _ (by decide)
  have wSc : w.regs.get .r13 = v.regs.get .r13 := by rw [seed]; exact Regs.get_set_ne _ .r12 .r13 _ (by decide)
  have wMem : w.mem = v.mem := by rw [seed]
  have wD : w.regs.get .rbx = v.regs.get .rbx := by rw [seed]; exact Regs.get_set_ne _ .r12 .rbx _ (by decide)
  have wpc : w.rip = base+196#64 := by
    rw [seed]
    change v.rip+6#64 = _
    rw [facts.pc,BitVec.add_assoc]
    rfl
  have hw := resources_move hrv wSP wPt wSc (fun p _ => by rw [wMem])
  refine ⟨(hcap.append hzero).append hseed,⟨wpc,?_,wSP.trans (vSP.trans cap.stack),
    wPt.trans (vPt.trans cap.point),wSc.trans (vSc.trans cap.scalar),?_,?_,?_,hw,?_⟩⟩
  · change w.ms = none; rw [seed]; exact facts.live
  · exact wD.trans ((facts.stable .rbx (by decide) (by decide) (by decide)).trans cap.out)
  · change w.regs.get .r12 = 255#64; rw [seed]; exact Regs.get_set_same v.regs .r12 255#64
  · rw [wMem,wSP,vSP,dst]; exact value
  · intro addr away
    rw [wMem]
    exact frame addr (cap.stack.symm ▸ away)

def entryTrace (s : Cpu) : List Event :=
  let u := capturedState s
  let v := execute (boundaryInfinityCode .entry) u
  (Crypto.BlsG1Mul.Standard.X86_64.parentTrace capture s ++
    Crypto.BlsG1Mul.Standard.X86_64.parentTrace (boundaryInfinityCode .entry) u) ++
    Crypto.BlsG1Mul.Standard.X86_64.parentTrace seedCounter v

theorem entry_public {base : Val} {a b : Authority} (s t : Cpu)
    (r : CaptureResources base a s) (r' : CaptureResources base b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : entryTrace s = entryTrace t := by
  let u := capturedState s
  let v := capturedState t
  have cs := capture_effect s r.live
  have ct := capture_effect t r'.live
  have rsp : u.regs.get .rsp = v.regs.get .rsp := by
    exact cs.stack.trans ((congrArg (fun k : Val => k-488#64) sp).trans ct.stack.symm)
  have pcS : u.rip = base+26#64 := cs.pc.trans (congrArg (fun k : Val => k+26#64) r.pc)
  have pcT : v.rip = base+26#64 := ct.pc.trans (congrArg (fun k : Val => k+26#64) r'.pc)
  obtain ⟨pool,lo,hi,away,apart,read,write⟩ := entry_infinity_access r.round
  obtain ⟨pool',lo',hi',away',apart',read',write'⟩ := entry_infinity_access r'.round
  have dst : u.regs.get .rsp = u.regs.get .rsp+boundaryDestination .entry := by simp [boundaryDestination]
  have dst' : v.regs.get .rsp = v.regs.get .rsp+boundaryDestination .entry := by simp [boundaryDestination]
  have ev := boundary_infinity_public (a := a) (b := b) .entry pcS pcT cs.live ct.live rsp
    pool dst lo hi away apart read read' write (by simpa only [rsp] using write')
  have fs := (boundary_infinity_data base u a .entry pcS cs.live pool dst lo hi away apart read write).2
  have ft := (boundary_infinity_data base v b .entry pcT ct.live pool' dst' lo' hi' away' apart' read' write').2
  have seed (x y : Cpu) (pc : x.rip = y.rip) :
      Crypto.BlsG1Mul.Standard.X86_64.parentTrace seedCounter x =
      Crypto.BlsG1Mul.Standard.X86_64.parentTrace seedCounter y := by
    change [(x.rip,_,([] : List Crypto.ARM64.Imported.DataAccess))] = [(y.rip,_,[])]
    rw [pc]
  change (Crypto.BlsG1Mul.Standard.X86_64.parentTrace capture s ++
    Crypto.BlsG1Mul.Standard.X86_64.parentTrace (boundaryInfinityCode .entry) u) ++
    Crypto.BlsG1Mul.Standard.X86_64.parentTrace seedCounter (execute (boundaryInfinityCode .entry) u) =
    (Crypto.BlsG1Mul.Standard.X86_64.parentTrace capture t ++
    Crypto.BlsG1Mul.Standard.X86_64.parentTrace (boundaryInfinityCode .entry) v) ++
    Crypto.BlsG1Mul.Standard.X86_64.parentTrace seedCounter (execute (boundaryInfinityCode .entry) v)
  rw [capture_public s t r.live r'.live (r.pc.trans r'.pc.symm) sp,ev,
    seed _ _ (fs.pc.trans ft.pc.symm)]

#print axioms entry_public
#print axioms entry_replay
end Crypto.BlsG1Mul.Standard.X86_64.ADX
