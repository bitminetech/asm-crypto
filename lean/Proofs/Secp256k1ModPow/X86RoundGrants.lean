import Proofs.Secp256k1ModPow.X86InvocationGeometry

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.X86_64 (DataByte)

structure RoundAccess (a : Authority) (s : Cpu) : Prop where
  stackRead : ∀ p, (workArea s).Contains p → canonical p = true ∧ a.readable p
  stackWrite : ∀ p, (workArea s).Contains p → canonical p = true ∧ a.writable p
  tableRead : ∀ p, (constantTable s).Contains p → canonical p = true ∧ a.readable p
  exponentRead : ∀ p, (publicExponent s).Contains p → canonical p = true ∧ a.readable p

theorem Invocation.opened_access {base : Val} (c : Invocation base) : RoundAccess c.authority (opened c.cpu) := by
  refine ⟨fun p h => c.frameRead p (c.area_inside p h), fun p h => c.frameWrite p (c.area_inside p h), ?_, ?_⟩
  · intro p h
    rw [c.opened_table] at h
    exact c.config.read p (regionSlice_inside _ 0 40 c.config.extent (by change 40 ≤ 104; decide) p h)
  · intro p h
    rw [c.opened_exp] at h
    exact c.exponent.read p h

theorem RoundAccess.transport {a : Authority} {s t : Cpu} (r : RoundAccess a s)
    (area : workArea t = workArea s) (table : constantTable t = constantTable s)
    (exponent : publicExponent t = publicExponent s) : RoundAccess a t := by
  constructor
  · rw [area]; exact r.stackRead
  · rw [area]; exact r.stackWrite
  · rw [table]; exact r.tableRead
  · rw [exponent]; exact r.exponentRead

theorem RoundAccess.registers {a : Authority} {s t : Cpu} (r : RoundAccess a s)
    (same : LoopRegisters s t) : RoundAccess a t :=
  r.transport same.work_area same.table same.exponent

private theorem result_inside {s : Cpu} (g : RoundLayout s) (p : Val) (h : (resultSlot s).Contains p) :
    (workArea s).Contains p :=
  regionSlice_inside _ 88 32 g.area (by change 120 ≤ 152; decide) p h

private theorem input_inside {s : Cpu} (g : RoundLayout s) (p : Val) (h : (inputSlot s).Contains p) :
    (workArea s).Contains p :=
  regionSlice_inside _ 56 32 g.area (by change 88 ≤ 152; decide) p h

theorem RoundAccess.result_read {a : Authority} {s : Cpu} (r : RoundAccess a s)
    (g : RoundLayout s) (off width : Nat) (fit : off + width ≤ 32) :
    DataPermitted a ⟨false, (resultSlot s).base + BitVec.ofNat 64 off, width⟩ :=
  checked_access false g.result_valid (fun p h => r.stackRead p (result_inside g p h)) off width fit

theorem RoundAccess.result_write {a : Authority} {s : Cpu} (r : RoundAccess a s)
    (g : RoundLayout s) (off width : Nat) (fit : off + width ≤ 32) :
    DataPermitted a ⟨true, (resultSlot s).base + BitVec.ofNat 64 off, width⟩ :=
  checked_access true g.result_valid (fun p h => r.stackWrite p (result_inside g p h)) off width fit

theorem RoundAccess.child_read {a : Authority} {s : Cpu} (r : RoundAccess a s)
    (g : RoundLayout s) (site : ProductSite) (off width : Nat) (fit : off + width ≤ 32) :
    DataPermitted a ⟨false, (site.operandSlot s).base + BitVec.ofNat 64 off, width⟩ := by
  cases site
  · exact r.result_read g off width fit
  · exact checked_access false g.input_valid (fun p h => r.stackRead p (input_inside g p h)) off width fit

theorem RoundAccess.link_write {a : Authority} {s : Cpu} (r : RoundAccess a s) (g : RoundLayout s) :
    DataPermitted a ⟨true, s.regs.get .rsp - 8#64, 8⟩ := by
  have linked := checked_access true g.link_valid (fun p h => r.stackWrite p (g.link_in p h)) 0 8
    (by change 8 ≤ 8; decide)
  simpa only [nested_link_base, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using linked

theorem RoundAccess.square_read {a : Authority} {s : Cpu} (r : RoundAccess a s)
    (g : RoundLayout s) (off width : Nat) (fit : off + width ≤ 32) :
    DataPermitted a ⟨false, (squareSlot s).base + BitVec.ofNat 64 off, width⟩ :=
  checked_access false g.square_valid (fun p h => r.stackRead p
    (regionSlice_inside _ 120 32 g.area (by change 152 ≤ 152; decide) p h)) off width fit

theorem RoundAccess.square_write {a : Authority} {s : Cpu} (r : RoundAccess a s)
    (g : RoundLayout s) (off width : Nat) (fit : off + width ≤ 32) :
    DataPermitted a ⟨true, (squareSlot s).base + BitVec.ofNat 64 off, width⟩ :=
  checked_access true g.square_valid (fun p h => r.stackWrite p
    (regionSlice_inside _ 120 32 g.area (by change 152 ≤ 152; decide) p h)) off width fit

theorem RoundAccess.child {a : Authority} {s t : Cpu} {site : ProductSite} {base : Val} (r : RoundAccess a s)
    (g : RoundLayout s) (entry : ChildEntry site base s t) : Crypto.P256.ModMul.X86_64.CallGrants a (Crypto.Ed25519.ScalarMul.X86_64.reordered t) := by
  let layout := entry.regions
  have saved : savedBase t = (nestedSave s).base :=
    congrArg Region.base layout.save
  constructor
  · intro off width fit
    change DataPermitted a ⟨false, t.regs.get .rdi + BitVec.ofNat 64 off, width⟩
    rw [entry.left, ← site.left_base]
    cases site
    · exact r.result_read g off width fit
    · exact r.square_read g off width fit
  · intro off width fit
    change DataPermitted a ⟨false, t.regs.get .rsi + BitVec.ofNat 64 off, width⟩
    rw [entry.right, ← site.operand_base]
    exact r.child_read g site off width fit
  · intro off width fit
    change DataPermitted a ⟨false, t.regs.get .rdx + BitVec.ofNat 64 off, width⟩
    rw [entry.table]
    exact checked_access false g.table r.tableRead off width fit
  · intro off width fit
    change DataPermitted a ⟨true, t.regs.get .rcx + BitVec.ofNat 64 off, width⟩
    rw [entry.result, ← site.dst_base]
    cases site
    · exact r.square_write g off width fit
    · exact r.result_write g off width fit
  · intro off fit
    rw [show savedBase (Crypto.Ed25519.ScalarMul.X86_64.reordered t) = _ from saved]
    exact checked_access false g.save_valid (fun p h => r.stackRead p (g.save_in p h)) off 8 fit
  · intro off fit
    rw [show savedBase (Crypto.Ed25519.ScalarMul.X86_64.reordered t) = _ from saved]
    exact checked_access true g.save_valid (fun p h => r.stackWrite p (g.save_in p h)) off 8 fit
  · rw [show (Crypto.Ed25519.ScalarMul.X86_64.reordered t).regs.get .rsp = _ from entry.stack, ← nested_link_base]
    have link := checked_access false g.link_valid (fun p h => r.stackRead p (g.link_in p h)) 0 8
      (by change 8 ≤ 8; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using link

end Crypto.Secp256k1.ModPow.X86_64
