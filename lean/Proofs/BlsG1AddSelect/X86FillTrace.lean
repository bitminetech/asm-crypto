import Proofs.BlsG1AddSelect.X86Fill

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6300000

namespace Crypto.BlsG1AddSelect.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)

open Crypto.BlsG1Add.Standard.X86_64 hiding Invocation scopeAt fill_rights

private theorem pool_target {base : Val} {s : Cpu} (pc : s.rip = base+417#64)
    (live : s.ms = none) : (poolReady s).regs.get .rcx = (pool base).base := by
  rw [poolReady,pool_address _ live,Regs.get_set_same,pc]
  unfold pool
  bv_omega

private theorem copy_trace (s : Cpu) (i : Nat) (live : s.ms = none) :
    let next := s.rip+BitVec.ofNat 64 (if i = 0 then 3 else 4)
    wrapperEvents (copyLimb i) s =
      [(s.rip,loadLimb i,[⟨false,copyAddress s i,8⟩]),
       (next,storeLimb .r13 (BitVec.ofNat 64 (8*i)) 4,[⟨true,s.regs.get .r13+BitVec.ofNat 64 (8*i),8⟩]),
       (next+4#64,storeLimb .r13 (BitVec.ofNat 64 (48+8*i)) 4,[⟨true,s.regs.get .r13+BitVec.ofNat 64 (48+8*i),8⟩])] := by
  simp only [copyLimb,wrapperEvents,load_limb_access,store_limb_access,Option.getD_some]
  rw [load_limb _ _ live]
  rw [store_limb _ .r13 (BitVec.ofNat 64 (8*i)) 4 (by exact live)]
  simp [Regs.get_set_ne]

private theorem xy_public {a : Authority} {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (rights : FillRights a (s.regs.get .rcx) (s.regs.get .r13))
    (rights' : FillRights a (t.regs.get .rcx) (t.regs.get .r13))
    (pc : s.rip = t.rip) (pool : s.regs.get .rcx = t.regs.get .rcx)
    (dest : s.regs.get .r13 = t.regs.get .r13) (n : Nat) (limit : n ≤ 6) :
    wrapperEvents (fillXY n) s = wrapperEvents (fillXY n) t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have f := (fill_xy s a ls rights k (by omega)).1
    have g := (fill_xy t a lt rights' k (by omega)).1
    simp only [fillXY,wrapper_events_append,ih (by omega),copy_trace _ _ f.live,copy_trace _ _ g.live]
    simp only [copyAddress,f.pc,g.pc,f.stable .rcx (by decide),g.stable .rcx (by decide),
      f.stable .r13 (by decide),g.stable .r13 (by decide),pc,pool,dest]

private theorem zero_trace (s : Cpu) (live : s.ms = none) :
    wrapperEvents zeroLimb s =
      [(s.rip,storeLimb .rcx 0#64 3,[⟨true,s.regs.get .rcx,8⟩]),
       (s.rip+3#64,⟨.lea .q .rcx (fromReg .rcx 8#64),4⟩,[])] := by
  simp only [zeroLimb,wrapperEvents,store_limb_access,Option.getD_some,BitVec.add_zero]
  rw [store_limb _ _ _ _ live]
  rfl

private theorem z_public {a : Authority} {s t : Cpu} (dst : Val) (ls : s.ms = none) (lt : t.ms = none)
    (zero : s.regs.get .rax = 0#64) (zero' : t.regs.get .rax = 0#64)
    (cursor : s.regs.get .rcx = dst+96#64) (cursor' : t.regs.get .rcx = dst+96#64)
    (write : ∀ i : Fin 18, WriteWord a (dst+BitVec.ofNat 64 (8*i.val))) (pc : s.rip = t.rip)
    (n : Nat) (limit : n ≤ 6) :
    wrapperEvents (fillZ n) s = wrapperEvents (fillZ n) t := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have f := (fill_z s a dst ls zero cursor write k (by omega)).1
    have g := (fill_z t a dst lt zero' cursor' write k (by omega)).1
    simp only [fillZ,wrapper_events_append,ih (by omega),zero_trace _ f.live,zero_trace _ g.live,
      f.pc,g.pc,f.cursor,g.cursor,pc]

private theorem zero_setup_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents zeroSetup s = wrapperEvents zeroSetup t := by
  have trace (u : Cpu) (live : u.ms = none) :
      wrapperEvents zeroSetup u = [(u.rip,zeroSetup[0]!,[]),(u.rip+4#64,clearEax,[])] := by
    change [(u.rip,zeroSetup[0]!,[]),((step ⟨.lea .q .rcx (fromReg .r13 96#64),4⟩ u).rip,clearEax,[])] = _
    rw [Crypto.BlsFp2Neg.X86_64.lea_reg _ _ _ _ _ live]
  rw [trace _ ls,trace _ lt,pc]

private theorem cursor_setup_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents cursorSetup s = wrapperEvents cursorSetup t := by
  have trace (u : Cpu) (live : u.ms = none) :
      wrapperEvents cursorSetup u = [(u.rip,clearEdi,[]),(u.rip+2#64,setImmediate .r14 18#64 6,[])] := by
    change [(u.rip,clearEdi,[]),((step clearEdi u).rip,setImmediate .r14 18#64 6,[])] = _
    rw [clearEdi,clear_register _ _ live]
  rw [trace _ ls,trace _ lt,pc]

attribute [local irreducible] fillXY fillZ

private theorem materialize_events (s : Cpu) :
    wrapperEvents materialize s = wrapperEvents [poolAddress] s ++ wrapperEvents (fillXY 6) (poolReady s) ++
      wrapperEvents zeroSetup (copyReady s) ++ wrapperEvents (fillZ 6) (zeroReady s) ++
      wrapperEvents cursorSetup (clearedZ s) := by
  change wrapperEvents ([poolAddress] ++ fillXY 6 ++ zeroSetup ++ fillZ 6 ++ cursorSetup) s = _
  simp only [wrapper_events_append,execute_append]
  rfl

theorem materialize_public {base : Val} (c : Invocation base) {s t : Cpu}
    (pc : s.rip = base+417#64) (pc' : t.rip = s.rip)
    (ls : s.ms = none) (lt : t.ms = none) (work : s.regs.get .r13 = (layout c.cpu).work)
    (work' : t.regs.get .r13 = s.regs.get .r13) :
    wrapperEvents materialize s = wrapperEvents materialize t := by
  let d := (layout c.cpu).work
  have loc := pool_target pc ls
  have loc' := pool_target (pc'.trans pc) lt
  have oldWork (v : Cpu) (live : v.ms = none) : (poolReady v).regs.get .r13 = v.regs.get .r13 := by
    rw [poolReady,pool_address _ live,Regs.get_set_ne _ _ _ _ (by decide)]
  have poolPC : (poolReady s).rip = (poolReady t).rip := by rw [poolReady,poolReady,pool_address _ ls,pool_address _ lt,pc']
  have poolLive (v : Cpu) (live : v.ms = none) : (poolReady v).ms = none := by rw [poolReady,pool_address _ live]; exact live
  have rights := fill_rights c
  have l : FillRights c.authority ((poolReady s).regs.get .rcx) ((poolReady s).regs.get .r13) := by
    rw [loc,oldWork _ ls,work]
    exact rights
  have r : FillRights c.authority ((poolReady t).regs.get .rcx) ((poolReady t).regs.get .r13) := by
    rw [loc',oldWork _ lt,work',work]
    exact rights
  have xy := xy_public (poolLive _ ls) (poolLive _ lt) l r poolPC
    (loc.trans loc'.symm) (by rw [oldWork _ ls,oldWork _ lt,work']) 6 (by decide)
  have xf := (fill_xy (poolReady s) c.authority (poolLive _ ls) l 6 (by decide)).1
  have yf := (fill_xy (poolReady t) c.authority (poolLive _ lt) r 6 (by decide)).1
  change XYFacts (poolReady s) (copyReady s) 6 at xf
  change XYFacts (poolReady t) (copyReady t) 6 at yf
  have pxy : (copyReady s).rip = (copyReady t).rip := by rw [xf.pc,yf.pc,poolPC]
  have sx := zero_setup (copyReady s) xf.live
  have sy := zero_setup (copyReady t) yf.live
  have pcZ : (zeroReady s).rip = (zeroReady t).rip := by rw [zeroReady,zeroReady,sx,sy,pxy]
  have zl : (zeroReady s).ms = none := by rw [zeroReady,sx]; exact xf.live
  have zr : (zeroReady t).ms = none := by rw [zeroReady,sy]; exact yf.live
  have lv : (zeroReady s).regs.get .rax = 0#64 := by rw [zeroReady,sx,Regs.get_set_same]
  have rv : (zeroReady t).regs.get .rax = 0#64 := by rw [zeroReady,sy,Regs.get_set_same]
  have dl : (zeroReady s).regs.get .rcx = d+96#64 := by
    rw [zeroReady,sx,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_same,xf.stable _ (by decide),oldWork _ ls,work]
  have dr : (zeroReady t).regs.get .rcx = d+96#64 := by
    rw [zeroReady,sy,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_same,yf.stable _ (by decide),oldWork _ lt,work',work]
  have z := z_public d zl zr lv rv dl dr rights.write pcZ 6 (by decide)
  have endZl := (fill_z (zeroReady s) c.authority d zl lv dl rights.write 6 (by decide)).1
  have endZr := (fill_z (zeroReady t) c.authority d zr rv dr rights.write 6 (by decide)).1
  have finalPC : (clearedZ s).rip = (clearedZ t).rip := by
    change (execute (fillZ 6) (zeroReady s)).rip = (execute (fillZ 6) (zeroReady t)).rip
    rw [endZl.pc,endZr.pc,pcZ]
  have final := cursor_setup_public finalPC endZl.live endZr.live
  have top : wrapperEvents [poolAddress] s = wrapperEvents [poolAddress] t :=
    congrArg (fun p => ([(p,poolAddress,[])] : List Event)) pc'.symm
  have a := congrArg₂ List.append top xy
  have b := congrArg₂ List.append a (zero_setup_public pxy xf.live yf.live)
  have c := congrArg₂ List.append b z
  exact (materialize_events s).trans ((congrArg₂ List.append c final).trans (materialize_events t).symm)

end Crypto.BlsG1AddSelect.X86_64
