import Proofs.KzgBatchInverse.X86Launch

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)

def callEvents (adx : Bool) (k : Site) (s : Cpu) : List Event :=
  parentTrace (arguments k) s ++ [((prepared k s).rip,callAt (site k) (delta adx k),
    [⟨true,(prepared k s).regs.get .rsp - 8#64,8⟩])]

private theorem args_ok (adx : Bool) (k : Site) : checkFragment adx (startPC k) (arguments k) = true := by
  cases k with
  | forward => exact (fragments adx).forwardArgsOK
  | invert => exact (fragments adx).inverseArgsOK
  | output => exact (fragments adx).outputArgsOK
  | suffix => exact (fragments adx).suffixArgsOK

private theorem jump_ok (adx : Bool) (k : Site) : decodeAt adx (site k) =
    some (callAt (site k) (delta adx k)) := by
  cases k with
  | forward => exact (fragments adx).forwardCallOK
  | invert => exact (fragments adx).inverseCallOK
  | output => exact (fragments adx).outputCallOK
  | suffix => exact (fragments adx).suffixCallOK

variable {c d : Context} {s t : Cpu} {k : Site} {i : Nat}

private theorem target (h : Ready c s) (k : Site) : canonical (receiver c.adx c.base k) = true := by
  have inv := (h.tables.invExec 0 (by decide)).1
  have mul := (h.tables.productAccess 0 (by decide +kernel)).1
  have m : canonical (Multiply.address c.inv) = true := by simpa [Multiply.address] using mul
  rw [c.target] at m
  cases k with
  | invert => simpa using inv
  | _ => exact m

private theorem grants (auth : Authority) (k : Site) (s : Cpu) : DataGrants auth (arguments k) s := by
  rw [arg_bytes]
  cases k with
  | invert => exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  | _ => exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem prepared_stack (k : Site) (s : Cpu) : (prepared k s).regs.get .rsp = s.regs.get .rsp := by
  cases k <;> simp (config := {decide := true}) [prepared]

theorem Cursor.invoke (h : Cursor c i (startPC k) s) :
    c.Path s (callEvents c.adx k s) (entered c.adx c.base k s) := by
  have pc : (prepared k s).rip = c.base + BitVec.ofNat 64 (site k) := by
    change s.rip + BitVec.ofNat 64 (argSize k) = _
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add,position]
  have path : Crypto.X86_64.Linked.LinkedReplay (mainFamily c.adx c.base) c.auth s
      (parentTrace (arguments k) s) (prepared k s) := by
    rw [← prepare_effect k s h.live]
    exact fragment_replay (args_ok c.adx k) h.pc h.ready.code h.ready.rights
      (grants _ _ _) (by rw [prepare_effect k s h.live];exact h.live)
  have q := h.ready.rights
  refine Walk.main (path.append (child_call_replay (prepared k s) (site k) (delta c.adx k)
    pc h.live (target h.ready k) (path.keeps_code ⟨q.code,q.separate⟩ h.ready.code) q (jump_ok c.adx k)
    ?_ (by cases k <;> decide) ?_))
  · cases c.adx <;> cases k <;> decide +kernel
  · rw [prepared_stack,h.stack]
    rintro _ ⟨j,hj,rfl⟩
    have a := Scratch.link h.layout.good (by change 8 ≤ 208;decide)
    exact h.ready.write _ (.inl (a.area h.layout.good _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ a.valid j hj)))

theorem Cursor.launch (h : Cursor c i (startPC k) s) :
    Launch c k i s (entered c.adx c.base k s) :=
  ⟨h,entered_effect c.adx c.base k s,⟨_,h.invoke⟩⟩

end Crypto.Kzg.BatchInverse.X86_64
