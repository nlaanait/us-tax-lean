import LegalProofs.USTax.Corporate.Formation
import Init.Data.Nat.Coprime
import Init.Data.Nat.Lcm

namespace Legal.USTax.Corporate

private def scaleParty (k : Nat) (p : Transferor) : Transferor :=
  {p with lots := p.lots.map fun l => {l with value := k*l.value, basis := k*l.basis}
          operatingPurchaseDebt := p.operatingPurchaseDebt.map fun d => {d with recourseAssumed := k*d.recourseAssumed, nonrecourseSubjectTo := k*d.nonrecourseSubjectTo}
          investmentContractPrice := p.investmentContractPrice.map fun c => {c with
            coveredRights := c.coveredRights.map fun r => ⟨k*r.stockRights,k*r.warrants⟩
            coveredNonqualifiedPreferred := c.coveredNonqualifiedPreferred.map (k*·)
            cash := c.cash.map (k*·), classValues := c.classValues.map fun rows => rows.map fun (id,v) => (id,k*v)}
          restrictedServiceAwards := p.restrictedServiceAwards.map fun awards => awards.map fun a =>
            {a with grantValue := k*a.grantValue, firstEvent := a.firstEvent.map (·.scale k)}
          issuerDebtFacts := p.issuerDebtFacts.map fun f => {
            adjustedIssuePrice := f.adjustedIssuePrice.map (k*·), creditorBasis := f.creditorBasis.map (k*·),
            interestPreviouslyIncluded := f.interestPreviouslyIncluded.map (k*·),
            excludedCancellation := f.excludedCancellation.map (k*·), datedSecurity := f.datedSecurity.map (·.scale k)
            continuingCouponPayments := f.continuingCouponPayments.map fun rows => rows.map fun r =>
              {security := r.security.scale k, accruedInterest := k*r.accruedInterest
               interestPreviouslyIncluded := r.interestPreviouslyIncluded.map (k*·)}
            acquiredClaimFindings := f.acquiredClaimFindings.map fun rows => rows.map fun r =>
              {r with claimStock := {r.claimStock with value := k*r.claimStock.value}
                      earnedInterestStock := r.earnedInterestStock.map (fun c => {c with value := k*c.value})}
            acquiredClaimStockLedger := f.acquiredClaimStockLedger.map (fun l => {l with
              otherCouponStock := l.otherCouponStock.map (fun c => {c with value := k*c.value})})
            purchasedClaimSettlements := f.purchasedClaimSettlements.map fun rows =>
              rows.map fun row => {row with
                claimAdjustedBasis := k*row.claimAdjustedBasis
                remainingBondAdjustedBasis := k*row.remainingBondAdjustedBasis
                adjustedIssuePrice := k*row.adjustedIssuePrice
                excludedCancellation := k*row.excludedCancellation
                unincludedMarketDiscount := k*row.unincludedMarketDiscount}
            purchasedClaimTaxableAllocations := f.purchasedClaimTaxableAllocations.map fun rows =>
              rows.map fun r => {r with
                claimAdjustedBasis := k*r.claimAdjustedBasis
                remainingBondAdjustedBasis := k*r.remainingBondAdjustedBasis}}
          zeroValueFacts := p.zeroValueFacts.map fun fs => fs.map fun f =>
            {f with priorLoss := f.priorLoss.map fun loss =>
              {loss with amount := k*loss.amount, basisBefore := k*loss.basisBefore,
                         laterAdjustment := loss.laterAdjustment.map ((k : Int)*·)}}
          issuerPurchaseRights := p.issuerPurchaseRights.map fun r => ⟨k*r.stockRights,k*r.warrants⟩
          preferredIssues := p.preferredIssues.map fun i => {i with value := k*i.value}
          issuedClasses := p.issuedClasses.map fun c => {c with value := k*c.value}
          stockValue := k*p.stockValue, services := k*p.services, accruedInterest := k*p.accruedInterest
          nonsecurityClaim := k*p.nonsecurityClaim, cash := k*p.cash, otherBoot := k*p.otherBoot
          distributedAssets := p.distributedAssets.map fun assets => assets.map fun a =>
            {a with value := k*a.value, basis := k*a.basis}
          bootBasisToCorporation := p.bootBasisToCorporation.map (k*·)
          nonqualifiedPreferred := k*p.nonqualifiedPreferred, debt := k*p.debt
          abandonmentDeductibleDebt := p.abandonmentDeductibleDebt.map (fun rows => rows.map (fun (id,n) => (id,k*n)))
          debtAllocation := p.debtAllocation.map fun (id, amount) => (id, k*amount)
          nonexcepted358hAmount := p.nonexcepted358hAmount.map (k*·)
          earnouts := p.earnouts.map fun es => es.map (·.scale k)
          purchaseNote := p.purchaseNote.map (·.scale k)
          expenseSchedule := p.expenseSchedule.map fun s => {s with
            obligations := s.obligations.map fun o => {o with
              installmentAllocation := o.installmentAllocation.map (fun as => as.map (fun (id,n) => (id,k*n)))
              price := k*o.price, expense := k*o.expense, previouslyDeducted := k*o.previouslyDeducted}}
          deductibleDebt := k*p.deductibleDebt}

private def scaleSchedule (k : Nat) : RedemptionSchedule304 → RedemptionSchedule304
  | .uniformIssue => .uniformIssue
  | .identified bs => .identified (bs.map fun b => {b with
      value := k*b.value, basis := k*b.basis, redeemedValue := k*b.redeemedValue})

private def scaleAcquisition (k : Nat) (a : RelatedAcquisition) : RelatedAcquisition :=
  let source (t : DividendSource304) := {t with
    availableEP := t.availableEP.map (k*·),
    neitherTaxedNorCfcEP := t.neitherTaxedNorCfcEP.map (k*·)}
  {a with potentialAcquiringSource := a.potentialAcquiringSource.map source
          potentialIssuingSource := a.potentialIssuingSource.map source
          separateCashPrice := a.separateCashPrice.map (k*·)
          standaloneTargetBlockPrices := a.standaloneTargetBlockPrices.map (fun schedule =>
            {schedule with cashByLot := schedule.cashByLot.map (fun (id, price) => (id,k*price))})
          separateNotePrice := a.separateNotePrice.map (k*·)
          jointNoteRedemptionSellingCosts := a.jointNoteRedemptionSellingCosts.map (k*·)
          jointNoteShareholderOrganizationCost := a.jointNoteShareholderOrganizationCost.map (fun c => {c with amount := k*c.amount})
          jointNoteShareholderFacilitativeCost := a.jointNoteShareholderFacilitativeCost.map (fun c => {c with amount := k*c.amount})
          debts := a.debts.map fun b => {b with amount := k*b.amount}
          retainedParentBasis := a.retainedParentBasis.map (k*·)
          corporateDividend := a.corporateDividend.map fun f => {f with blocks := f.blocks.map fun b =>
            {b with proceeds := k*b.proceeds,basis := b.basis.map (k*·),included := b.included.map (k*·),deduction := b.deduction.map (k*·)}}
          subsidiaryStockAcquisitionCosts := a.subsidiaryStockAcquisitionCosts.map (k*·)
          redemptionSchedule := a.redemptionSchedule.map (scaleSchedule k)
          issuerSaleSchedule := a.issuerSaleSchedule.map (scaleSchedule k)
          distributionStockBasis := a.distributionStockBasis.map (k*·)
          acquiringAvailableEP := a.acquiringAvailableEP.map (k*·)
          issuingAvailableEP := a.issuingAvailableEP.map (k*·)
          bankFormation := a.bankFormation.map fun b => {b with securities := k*b.securities}}

def BindingOldShareSale.scaleAmounts (sale : BindingOldShareSale) (k : Nat) : BindingOldShareSale :=
  {sale with
    cashPaidToSeller := k*sale.cashPaidToSeller
    taxFacts := sale.taxFacts.map fun facts => {facts with
      soldBlockBasis := facts.soldBlockBasis.map (k*·)
      sellerCosts := facts.sellerCosts.map (k*·)
      buyerCosts := facts.buyerCosts.map (k*·)}}

def scaleExchange (k : Nat) (x : Exchange) : Exchange :=
  let positions (ps : List Position) := ps.map fun p => {p with value := k*p.value}
  let values (as : List ValuedAsset) := as.map fun a => {a with value := k*a.value}
  let investment (f : InvestmentFacts) := {f with
    underlyingEntities := f.underlyingEntities.map fun es => es.map fun e => {e with assets := values e.assets}
    plannedCompany := f.plannedCompany.map fun c => {c with assets := values c.assets}
    subsidiaryStructure := f.subsidiaryStructure.map fun g => {g with
      companies := g.companies.map fun c => {c with assets := values c.assets}}}
  let successor := x.successiveIssue.map fun s => {s with
    parties := s.parties.map (scaleParty k)
    existingAssets := s.existingAssets.map positions
    investment := investment s.investment
    postLookThrough := s.postLookThrough.map positions}
  {x with successiveIssue := successor
          separateContractClosings := x.separateContractClosings.map fun s => {s with
            firstExistingAssets := s.firstExistingAssets.map positions
            firstInvestment := s.firstInvestment.map investment
            firstPostLookThrough := s.firstPostLookThrough.map positions
            earlierLotValuesAtSecond := s.earlierLotValuesAtSecond.map (·.map fun (id,v) =>
              (id,v.map (k*·)))}
          priorShareSurrender := x.priorShareSurrender.map (·.scale k)
          cashDebtPurchase := x.cashDebtPurchase.map fun p =>
            {p with remainingMarketDiscount := p.remainingMarketDiscount.map (k*·)}
          bindingOldShareSale := x.bindingOldShareSale.map (·.scaleAmounts k)
          bindingNewShareSale := x.bindingNewShareSale.map fun row =>
            {row with sale := row.sale.scaleAmounts k
                      priceEvidence := match row.priceEvidence with
                        | .issueFairValue => .issueFairValue
                        | .separatePrices value propertyPrice salePrice =>
                          .separatePrices (k*value) propertyPrice salePrice}
          ordinaryGiftHistories := x.ordinaryGiftHistories.map fun hs => hs.map fun h =>
            {h with unitsPerDollar := k*h.unitsPerDollar, earlierPresentGifts := k*h.earlierPresentGifts}
          inKindRedemption := x.inKindRedemption.map fun r => {r with
            redeemedBasis := k*r.redeemedBasis, propertyValueAtRedemption := k*r.propertyValueAtRedemption,
            equalizingCash := k*r.equalizingCash,
            issuerCashForPurchaseDuty := r.issuerCashForPurchaseDuty.map (k*·),
            departingAvailableEP := r.departingAvailableEP.map (k*·),
            stockBasisAvailable301 := r.stockBasisAvailable301.map (k*·),
            purchaseTerms := r.purchaseTerms.map fun
              | .declinedPurchaseOption => .declinedPurchaseOption
              | .dischargedPrimaryObligation price earnings =>
                .dischargedPrimaryObligation (k*price) (earnings.map (k*·))}
          stockConduitRedemption := x.stockConduitRedemption.map fun r => {r with
            equalizingCash := k*r.equalizingCash,
            separateDistribution := r.separateDistribution.map fun facts => {facts with
              distributedStockValue := k*facts.distributedStockValue,
              departingStockBasis := k*facts.departingStockBasis,
              availableEP := facts.availableEP.map (k*·),
              stockBasisAvailable301 := facts.stockBasisAvailable301.map (k*·),
              capitalContributionBasisIncrease := facts.capitalContributionBasisIncrease.map (k*·)},
            directValues := r.directValues.map fun rows => rows.map fun row => {row with
              acquiredStockValue := k*row.acquiredStockValue,buyerCashPaid := k*row.buyerCashPaid},
            blocks := r.blocks.map fun b => {b with basis := b.basis.map (k*·)},
            constructiveDividends := r.constructiveDividends.map fun ds =>
              ds.map fun d => {d with amount := k*d.amount}}
          soleOwnerFixedSenior := x.soleOwnerFixedSenior.map fun s => {s with
            priorityPerShare := k*s.priorityPerShare, netLiquidationBefore := k*s.netLiquidationBefore,
            netLiquidationAfter := k*s.netLiquidationAfter,
            priorBlocks := s.priorBlocks.map fun b => {b with value := k*b.value,basis := k*b.basis},
            commonComponentByLot := s.commonComponentByLot.map fun rows => rows.map fun (id,v) => (id,k*v)}
          soleOwnerContribution := x.soleOwnerContribution.map fun f => {f with
            equityByLot := f.equityByLot.map fun rows => rows.map fun (id,n) => (id,k*n),
            equalRightsClassBlocks := f.equalRightsClassBlocks.map fun rows =>
              rows.map fun (cls,bs) => (cls,bs.map fun b => {b with value := k*b.value, basis := k*b.basis}),
            priorBlocks := f.priorBlocks.map fun bs => bs.map fun b => {b with value := k*b.value, basis := k*b.basis}}
          assetPlan := x.assetPlan.map (·.scale k), parties := x.parties.map (scaleParty k), international := x.international.map (·.scale k)
          awardPropertySubscription := x.awardPropertySubscription.map fun s => {s with
            stock := {s.stock with value := k*s.stock.value},
            parcel := {s.parcel with value := k*s.parcel.value, basis := k*s.parcel.basis},
            operatingAssets := positions s.operatingAssets}
          forwardTriangularMerger := x.forwardTriangularMerger.map fun m => {m with
            parentStockValue := k*m.parentStockValue, targetGrossAssetValue := k*m.targetGrossAssetValue,
            assumedLiabilities := m.assumedLiabilities.map (k * ·),
            bootValue := m.bootValue.map (k * ·),
            parentBasisInSurvivorBefore := m.parentBasisInSurvivorBefore.map (k * ·),
            targetLots := m.targetLots.map fun l => {l with value := k*l.value, basis := k*l.basis}}
          reverseTriangularMerger := x.reverseTriangularMerger.map fun m => {m with
            parentStockValue := k*m.parentStockValue, bootValue := m.bootValue.map (k * ·),
            assumedLiabilities := m.assumedLiabilities.map (k * ·),
            parentBasisInSubsidiaryBefore := m.parentBasisInSubsidiaryBefore.map (k * ·),
            targetShareholderAggregateBasis := m.targetShareholderAggregateBasis.map (k * ·),
            targetGrossAssetValue := k*m.targetGrossAssetValue,
            targetLots := m.targetLots.map fun l => {l with value := k*l.value, basis := k*l.basis}}
          typeBReorganization := x.typeBReorganization.map fun b => {b with
            acquirerStockValue := k * b.acquirerStockValue,
            bootValue := b.bootValue.map (k * ·),
            parentBasisInAcquirerBefore := b.parentBasisInAcquirerBefore.map (k * ·),
            shareholders := b.shareholders.map fun h => {h with
              blocks := h.blocks.map fun blk => {blk with value := k * blk.value, basis := k * blk.basis}}}
          typeERecapitalization := x.typeERecapitalization.map fun e => {e with
            holders := e.holders.map fun h => {h with
              stockValue := k * h.stockValue,
              newSecurityValue := h.newSecurityValue.map (k * ·),
              newSecurityPrincipal := h.newSecurityPrincipal.map (k * ·),
              cash := h.cash.map (k * ·),
              nonqualifiedPreferred := h.nonqualifiedPreferred.map (k * ·),
              ratableEP := h.ratableEP.map (k * ·),
              acquirerWarrants := h.acquirerWarrants.map (k * ·),
              accruedInterestAttributable := h.accruedInterestAttributable.map (k * ·),
              blocks := h.blocks.map fun blk => {blk with
                principalAmount := blk.principalAmount.map (k * ·),
                value := k * blk.value, basis := k * blk.basis}}}
          typeFReorganization := x.typeFReorganization.map fun f => {f with
            acquirerStockValue := k * f.acquirerStockValue,
            bootValue := f.bootValue.map (k * ·),
            targetLots := f.targetLots.map fun l => {l with value := k * l.value, basis := k * l.basis},
            separateDistributions := f.separateDistributions.map fun ds => ds.map fun d => {d with cash := k * d.cash},
            shareholders := f.shareholders.map fun h => {h with
              blocks := h.blocks.map fun blk => {blk with value := k * blk.value, basis := k * blk.basis}}}
          triangularTypeCMerger := x.triangularTypeCMerger.map fun m => {m with
            parentStockValue := k * m.parentStockValue,
            bootValue := m.bootValue.map (k * ·),
            assumedLiabilities := m.assumedLiabilities.map (k * ·),
            parentBasisInSubsidiaryBefore := m.parentBasisInSubsidiaryBefore.map (k * ·),
            shareholders := m.shareholders.map fun shs => shs.map fun h => {h with
              cash := h.cash.map (k * ·),
              nonqualifiedPreferred := h.nonqualifiedPreferred.map (k * ·),
              ratableEP := h.ratableEP.map (k * ·),
              blocks := h.blocks.map fun blk => {blk with value := k * blk.value, basis := k * blk.basis}},
            targetGrossAssetValue := k * m.targetGrossAssetValue,
            targetLots := m.targetLots.map fun l => {l with value := k * l.value, basis := k * l.basis}}
          foreignAssetTransfer := x.foreignAssetTransfer.map fun f => {f with
            lot := {f.lot with value := k*f.lot.value, basis := k*f.lot.basis}}
          investment := investment x.investment
          existingAssets := positions x.existingAssets, postLookThrough := x.postLookThrough.map positions
          bankruptcyStockUsed := x.bankruptcyStockUsed.map (k*·)
          courtTaxYears := x.courtTaxYears.map fun ys => ys.map (·.scale k)
          courtPayments := x.courtPayments.map fun ps => ps.map fun p => {p with
            replacementSecurity := p.replacementSecurity.map fun n => {n with
              oldStatedPrincipal := k*n.oldStatedPrincipal, newStatedPrincipal := k*n.newStatedPrincipal,
              surrenderedFairValue := k*n.surrenderedFairValue,
              deemedStockRecapitalization := n.deemedStockRecapitalization.map fun r => {r with
                priorEligibleBlocks := r.priorEligibleBlocks.map fun bs => bs.map fun b =>
                  {b with value := k * b.value, basis := k * b.basis}}}
            debtorCollateral := p.debtorCollateral.map fun rows => rows.map fun c => {c with value := k*c.value, basis := k*c.basis}
            commonWarrantAssets := p.commonWarrantAssets.map fun rows => rows.map fun s => {s with value := k*s.value, basis := k*s.basis}
            assets := p.assets.map fun s => {s with value := k*s.value, basis := k*s.basis}
            cash := p.cash.map fun a => {a with amount := k*a.amount, ratableEP := a.ratableEP.map (k*·)}
            claim := p.claim.map fun c => {c with
              adjustedIssuePrice := k*c.adjustedIssuePrice,
              holderBasis := k*c.holderBasis, otherExcluded := c.otherExcluded.map (k*·)}}
          relatedAcquisition := x.relatedAcquisition.map (scaleAcquisition k)
          stockSaleSeries := x.stockSaleSeries.map fun series => {series with
            sales := series.sales.map (scaleAcquisition k), acquiringDividendBudget := k*series.acquiringDividendBudget,
            issuingDividendBudget := k*series.issuingDividendBudget,
            jointFormationIssue := series.jointFormationIssue.map (JointSeriesIssue304.scale k),
            timeline := series.timeline.map fun t => {t with
              sourcePeriods := t.sourcePeriods.map fun periods =>
                let scalePeriods := fun (ps : List EarningsPeriod304) => ps.map fun p => {p with availableEP := k*p.availableEP}
                ⟨scalePeriods periods.acquiring,scalePeriods periods.issuing⟩
              years := t.years.map fun y =>
              {y with acquiringBudget := k*y.acquiringBudget, issuingBudget := k*y.issuingBudget}}}
          cashUnderwritings := x.cashUnderwritings.map fun u => {u with
            cash := k*u.cash, principalResale := u.principalResale.map fun r => {r with
              issuerCash := k*r.issuerCash, basisAdjustment := (k : Int)*r.basisAdjustment
              sellingCosts := r.sellingCosts.map (k*·), purchaserCosts := r.purchaserCosts.map (k*·)}}
          founderTransfers := x.founderTransfers.map fun t =>
            {t with giftTaxBasisIncrease := k*t.giftTaxBasisIncrease,
                    serviceFacts := t.serviceFacts.map (·.scale k),
                    debtAllocation := t.debtAllocation.map fun a => {
                      cashFromCreditor := k*a.cashFromCreditor, vestedServices := k*a.vestedServices
                      interest := k*a.interest, interestPreviouslyIncluded := k*a.interestPreviouslyIncluded, gift := k*a.gift}
                    notePayments := t.notePayments.map fun ns => ns.map fun n => {n with
                      retirement := match n.retirement with
                        | .recourse aip ex => .recourse (k*aip) (ex.map (k*·))
                        | .nonrecoursePar outstanding => .nonrecoursePar (k*outstanding)
                      ratableDiscount := n.ratableDiscount.map fun d => {d with
                        discountAtAcquisition := k*d.discountAtAcquisition, previouslyAccounted := k*d.previouslyAccounted}
                      convertibleCall := n.convertibleCall.map fun c => {
                        statedCall := c.statedCall.map (k*·), unconditionalYearInterest := c.unconditionalYearInterest.map (k*·)
                        comparableCall := k*c.comparableCall, provenExcessBorrowingCost := k*c.provenExcessBorrowingCost}
                      shareValue := k*n.shareValue, interestPaid := k*n.interestPaid
                      priorInterestIncome := k*n.priorInterestIncome, holderBasis := n.holderBasis.map (k*·)
                      accruedMarketDiscount := n.accruedMarketDiscount.map (k*·), deductiblePremium := n.deductiblePremium.map (k*·)}
                    repurchase := t.repurchase.map fun r => {
                      adjustedIssuePrice := k*r.adjustedIssuePrice, deductiblePremium := r.deductiblePremium.map (k*·)}
                    debtTerms := t.debtTerms.map fun terms => match terms with
                      | .recourse e => .recourse (e.map (k*·)) | .nonrecourseCollateral => .nonrecourseCollateral
                    principalDischarged := t.principalDischarged.map (k*·), creditorBasis := t.creditorBasis.map (k*·)}}

/-- Every monetary output is a numerator in input units divided by denominator.
Identifiers, dates, shares and voting power retain their original units. -/
structure ExactFormation where
  denominator : Nat
  result : FormationResult
  zeroValueHistory : List (Nat × ZeroValueFact)

private def refineUnits (x : Exchange) (denominator : Nat) (remaining : Nat) :
    Except FormationReview ExactFormation := do
  let scaled := if denominator == 1 then x else scaleExchange denominator x
  match assessFormation scaled with
  | .ok result => return ⟨denominator, result, scaled.parties.flatMap fun p =>
      (p.zeroValueFacts.getD []).map fun f => (p.id, f)⟩
  | .error why =>
    if why.scaleFactor ≤ 1 then throw why
    match remaining with
    | 0 => throw (review .invariant "allocationBound" "§351(h)(2)" "monetary allocation refinement exceeded the number of allocation sites")
    | n+1 => refineUnits x (denominator * why.scaleFactor) n

private theorem refineUnits_checked (x : Exchange) (fuel denominator : Nat) (positive : 0 < denominator) :
    match refineUnits x denominator fuel with
    | .ok r => 0 < r.denominator ∧
        assessFormation (if r.denominator == 1 then x else scaleExchange r.denominator x) = .ok r.result
    | .error why => why.scaleFactor ≤ 1 := by
  induction fuel generalizing denominator with
  | zero =>
    rw [refineUnits]
    dsimp only
    cases h : assessFormation (if denominator == 1 then x else scaleExchange denominator x) with
    | ok result => exact ⟨positive,h⟩
    | error why =>
      dsimp only
      by_cases small : why.scaleFactor ≤ 1
      · simp only [small, ↓reduceIte]
        exact small
      · simp only [small, ↓reduceIte]
        exact Nat.le_refl 1
  | succ n ih =>
    rw [refineUnits]
    dsimp only
    cases h : assessFormation (if denominator == 1 then x else scaleExchange denominator x) with
    | ok result => exact ⟨positive,h⟩
    | error why =>
      dsimp only
      by_cases small : why.scaleFactor ≤ 1
      · simp only [small, ↓reduceIte]
        exact small
      · simp only [small, ↓reduceIte]
        exact ih _ (Nat.mul_pos positive (by omega))

/-- The retry budget counts allocation sites from the actual lots, classes
and optional schedules. An evaluator-wide allocation cover remains open. -/
def allocationRetryBudget (x : Exchange) : Nat :=
  let partyAllocations (ps : List Transferor) :=
    (ps.map fun p => 5*p.lots.length + p.issuedClasses.length + p.preferredIssues.length + 2).sum
  let contractAllocations (ps : List Transferor) := (ps.map fun p => if p.investmentContractLots.isSome then
    1 + 3 * p.issuedClasses.length else 0).sum
  let earnoutAllocations (ps : List Transferor) :=
    (ps.flatMap (fun p => p.earnouts.getD [])).foldl (fun n e => n + 2*e.years.length+1) 0
  let partySites := partyAllocations x.parties
  let contractSites := contractAllocations x.parties
  -- The second issuance independently settles the carried stock and new property
  -- against its own issue classes. Its monetary schedules also use the common scale.
  let successorSites := x.successiveIssue.elim 0 fun s =>
    partyAllocations s.parties + contractAllocations s.parties + earnoutAllocations s.parties
  let priorSites := x.soleOwnerContribution.elim 0 fun f =>
    ((f.priorBlocks.getD []).length + (((f.equalRightsClassBlocks.getD []).map fun r => r.2.length).sum)) *
      (2 + (x.parties.flatMap (·.lots)).length)
  let rows := x.holdings.length
  let reconstruction := 2 * rows * (x.parties.length + x.cashUnderwritings.length)
  let payments := x.courtPayments.getD []
  let courtSites := 2 * payments.length + (payments.filter (·.commonWarrantAssets.isSome)).length +
    2 * (payments.filter (·.replacementSecurity.isSome)).length + (payments.filterMap (fun p => p.replacementSecurity.bind (·.deemedStockRecapitalization))).foldl (fun n r => n + 2 + (r.priorEligibleBlocks.getD []).length) 0
  let redemptionSites := x.relatedAcquisition.elim 0 fun a => match a.redemptionSchedule.orElse (fun _ => a.issuerSaleSchedule) with
    | some (.identified bs) => 2 * bs.length
    | some .uniformIssue => 2
    | none => 0
  let seriesSites := x.stockSaleSeries.elim 0 fun s => (s.sales.map fun a =>
    a.corporateDividend.elim 0 (·.blocks.length) + (a.redemptionSchedule.elim 0 fun schedule => match schedule with
      | .identified bs => bs.length | .uniformIssue => 1)).sum
  let redemptionSites := seriesSites + redemptionSites + x.relatedAcquisition.elim 0 (fun a => a.corporateDividend.elim 0 (·.blocks.length))
  let noteSites := (x.founderTransfers.map fun t => (t.notePayments.getD []).length).sum
  let awardPriceSites := (x.founderTransfers.map fun t =>
    2 * (t.serviceFacts.bind (·.restrictedIssuerAward)).elim 0 (·.priceProperties.length)).sum
  let expenseSites := (x.parties.map fun p => if p.expenseSchedule.isSome then 8*p.lots.length else 0).sum
  let receiptSites := (x.parties.map fun p => p.purchaseNote.elim 0 fun n => (n.lots.map fun l => 4 + 2*l.receipts.length).sum).sum
  let conditionalSites := (x.parties.map fun p => p.expenseSchedule.elim 0 fun s =>
    if p.purchaseNote.isSome && s.obligations.any (·.conditional) then p.lots.length*(2*(s.throughDate/10000+1-x.date/10000)+5*s.obligations.length+3) else 0).sum
  let royaltySites := x.international.elim 0 fun f => (f.owners.flatMap (·.lots)).foldl (fun n l =>
    match l.rule with
    | .intangible ys => n+ys.length
    | .intangibleHistory ys e => n+ys.length+1+(e.facts.continuingYears.getD []).length
    | .returningIntangible _ f => n+1+(f.continuingYears.getD []).length
    | _ => n) 0
  let importationSites := x.international.elim 0 fun f =>
    let lots := f.owners.flatMap (·.lots)
    3 * (lots.filter (·.debtFinancedBefore.isSome)).length +
      (lots.filter (·.partialGRASale.isSome)).length
  let mergerSites := x.assetPlan.elim 0 fun m =>
    3 * (m.shareholders.map (fun h => h.blocks.length)).sum +
    if m.failedAcquisitiveLiquidation.isSome then 2 * m.shareholders.length else 0
  let earnoutSites := earnoutAllocations x.parties
  -- A documented shared-collateral order can make each claim allocate
  -- once against each parcel in its single secured tier.
  let annualSites := (x.courtTaxYears.getD []).length * ((x.courtPayments.getD []).length + 1) +
    ((x.courtTaxYears.getD []).map fun y => 2*y.successorRegister.elim 0 (fun sr => sr.parcels.length) + y.additionalDischarges.length + y.attributes.length +
      y.ordinaryBasisRegister.elim 0 (fun r => (2 ^ ((r.securityHistory.getD []).filter (fun h => h.changes.any (·.principalBasisPurpose.isNone))).length) *
        ((6+r.securedBasisOrder.elim 0 (·.claims.length)) *
          (r.property.length + y.successorRegister.elim 0 (fun sr => sr.parcels.length)) + r.foreignCredits.length + 2))).sum
  let typeESites := x.typeERecapitalization.elim 0 fun e => (e.holders.map fun h => 1 + 3 * h.blocks.length).sum
  let triangularCSites := x.triangularTypeCMerger.elim 0 fun m => (m.shareholders.getD []).foldl (fun n h => n + h.blocks.length) 0
  contractSites + annualSites + priorSites + conditionalSites + earnoutSites + mergerSites +
    importationSites + royaltySites + receiptSites + expenseSites + noteSites + awardPriceSites + redemptionSites +
    courtSites + partySites + successorSites + reconstruction + 8*x.cashUnderwritings.length + 3*x.founderTransfers.length + typeESites + triangularCSites

/-- Retry an indivisible posting in finer monetary units. -/
def assessExact (x : Exchange) : Except FormationReview ExactFormation :=
  refineUnits x 1 (allocationRetryBudget x)

/-- Every step is one actual positive refinement request from the ordinary
evaluator, in exactly the units used by the public retry loop. -/
inductive AllocationRetryPath (x : Exchange) : Nat → Nat → Prop
  | empty (units : Nat) : AllocationRetryPath x units 0
  | extend {units count : Nat} {why : FormationReview}
      (asked : assessFormation (if units == 1 then x else scaleExchange units x) = .error why)
      (finer : 1 < why.scaleFactor)
      (remaining : AllocationRetryPath x (units * why.scaleFactor) count) :
      AllocationRetryPath x units (count+1)

private theorem refineUnits_failureSource (x : Exchange) (units fuel : Nat) (positive : 0 < units)
    (why : FormationReview) (failed : refineUnits x units fuel = .error why) :
    (∃ d, 0 < d ∧ why.scaleFactor ≤ 1 ∧
      assessFormation (if d == 1 then x else scaleExchange d x) = .error why) ∨
    (why.code = "allocationBound" ∧ AllocationRetryPath x units (fuel+1)) := by
  induction fuel generalizing units with
  | zero =>
    rw [refineUnits] at failed
    dsimp only at failed
    cases result : assessFormation (if units == 1 then x else scaleExchange units x) with
    | ok r => simp only [result] at failed; cases failed
    | error next =>
      simp only [result] at failed
      by_cases small : next.scaleFactor ≤ 1
      · simp only [small, ↓reduceIte] at failed
        cases failed
        exact Or.inl ⟨units,positive,small,result⟩
      · simp only [small, ↓reduceIte] at failed
        cases failed
        exact Or.inr ⟨rfl,.extend result (by omega) (.empty _)⟩
  | succ n ih =>
    rw [refineUnits] at failed
    dsimp only at failed
    cases result : assessFormation (if units == 1 then x else scaleExchange units x) with
    | ok r => simp only [result] at failed; cases failed
    | error next =>
      simp only [result] at failed
      by_cases small : next.scaleFactor ≤ 1
      · simp only [small, ↓reduceIte] at failed
        cases failed
        exact Or.inl ⟨units,positive,small,result⟩
      · simp only [small, ↓reduceIte] at failed
        have finer : 1 < next.scaleFactor := by omega
        rcases ih _ (Nat.mul_pos positive (by omega)) failed with terminal | ⟨code,path⟩
        · exact Or.inl terminal
        · exact Or.inr ⟨code,.extend result finer path⟩

private theorem refineUnits_exhaustion_of_path (x : Exchange) (units fuel : Nat)
    (path : AllocationRetryPath x units (fuel+1)) :
    ∃ why, refineUnits x units fuel = .error why ∧ why.code = "allocationBound" := by
  induction fuel generalizing units with
  | zero =>
    cases path with
    | extend asked finer _ =>
      rw [refineUnits]
      dsimp only
      simp only [asked, Nat.not_le_of_gt finer, ↓reduceIte]
      exact ⟨_,rfl,rfl⟩
  | succ n ih =>
    cases path with
    | extend asked finer remaining =>
      rw [refineUnits]
      dsimp only
      simp only [asked, Nat.not_le_of_gt finer, ↓reduceIte]
      exact ih _ remaining

/-- Without assuming an allocation cover, failure either comes from the
ordinary evaluator in positive units or has a concrete exhausted retry path. -/
theorem assessExact_failureSource (x : Exchange) (why : FormationReview)
    (failed : assessExact x = .error why) :
    (∃ d, 0 < d ∧ why.scaleFactor ≤ 1 ∧
      assessFormation (if d == 1 then x else scaleExchange d x) = .error why) ∨
    (why.code = "allocationBound" ∧ AllocationRetryPath x 1 (allocationRetryBudget x + 1)) :=
  refineUnits_failureSource x 1 _ (by decide) why failed

/-- Any reachable path longer than the production fuel forces the fallback. -/
theorem assessExact_exhaustion_of_path (x : Exchange)
    (path : AllocationRetryPath x 1 (allocationRetryBudget x + 1)) :
    ∃ why, assessExact x = .error why ∧ why.code = "allocationBound" :=
  refineUnits_exhaustion_of_path x 1 _ path

/-- A positive common normalization bounds every real allocator retry path,
even when the certificate is supplied as a transition invariant instead of
a list of static allocation sites. Each retry at least doubles the scale. -/
theorem AllocationRetryPath.boundedByCommonScale (x : Exchange) (common : Nat)
    (commonPositive : 0 < common)
    (preserved : ∀ units why, units ∣ common →
      assessFormation (if units == 1 then x else scaleExchange units x) = .error why →
      1 < why.scaleFactor → units * why.scaleFactor ∣ common)
    {units count : Nat} (path : AllocationRetryPath x units count) (divides : units ∣ common) :
    2 ^ count * units ≤ common := by
  induction path with
  | empty units => simpa using Nat.le_of_dvd commonPositive divides
  | @extend units count why asked finer rest ih =>
    have next := ih (preserved units why divides asked finer)
    calc
      2 ^ (count+1) * units = 2 ^ count * (units*2) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 2 ^ count * (units*why.scaleFactor) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ common := next

/-- A common-unit transition invariant and its numerical size rule out an
exhausted production path without characterizing any substantive tax rule. -/
theorem assessExact_failureSource_of_commonScale (x : Exchange) (common : Nat)
    (commonPositive : 0 < common)
    (preserved : ∀ units why, units ∣ common →
      assessFormation (if units == 1 then x else scaleExchange units x) = .error why →
      1 < why.scaleFactor → units * why.scaleFactor ∣ common)
    (room : common < 2 ^ (allocationRetryBudget x + 1))
    (why : FormationReview) (failed : assessExact x = .error why) :
    ∃ units, 0 < units ∧ why.scaleFactor ≤ 1 ∧
      assessFormation (if units == 1 then x else scaleExchange units x) = .error why := by
  rcases assessExact_failureSource x why failed with ordinary | ⟨_, path⟩
  · exact ordinary
  · have bound := AllocationRetryPath.boundedByCommonScale x common commonPositive preserved path (Nat.one_dvd _)
    simp only [Nat.mul_one] at bound
    omega

/-- At the public assessment boundary every successful posting is the ordinary
formation evaluator's result in the reported positive unit denominator. A
top-level error never asks the caller to retry at a finer monetary unit. -/
theorem assessExact_checked (x : Exchange) :
    match assessExact x with
    | .ok r => 0 < r.denominator ∧
        assessFormation (if r.denominator == 1 then x else scaleExchange r.denominator x) = .ok r.result
    | .error why => why.scaleFactor ≤ 1 :=
  refineUnits_checked x _ 1 (by decide)

/-- No internal allocation retry on positive total weight can be the error
returned by the public exact assessment, irrespective of the exchange. -/
theorem assessExact_no_allocator_retry (x : Exchange) (amount weight total : Nat)
    (positive : 0 < total) (why : FormationReview)
    (retry : allocateAmount amount weight total = .error why) :
    assessExact x ≠ .error why := by
  intro returned
  have small := assessExact_checked x
  rw [returned] at small
  exact (Nat.not_lt_of_ge small) (allocateAmount_error_refines amount weight total positive why retry)

/-- An allocation whose amount is measured in monetary units. The weight
and its total are either both monetary or both unchanged unit counts. -/
structure MonetaryAllocationSite where
  amount : Nat
  weight : Nat
  total : Nat
  monetaryWeights : Bool

def scaledAllocation (s : MonetaryAllocationSite) (d : Nat) : Except FormationReview Nat :=
  let k := if s.monetaryWeights then d else 1
  allocateAmount (d*s.amount) (k*s.weight) (k*s.total)

/-- Scaling the weights with the money, when necessary, leaves their ratio
unchanged. Every returned numerator satisfies the same independent equation. -/
theorem scaledAllocation_iff (s : MonetaryAllocationSite) (d part : Nat)
    (positive : 0 < d) (total : 0 < s.total) :
    scaledAllocation s d = .ok part ↔ d*(s.amount*s.weight) = part*s.total := by
  let k := if s.monetaryWeights then d else 1
  have hk : 0 < k := by unfold k; split <;> omega
  change allocateAmount (d*s.amount) (k*s.weight) (k*s.total) = .ok part ↔ _
  rw [allocateAmount_iff _ _ _ _ (Nat.mul_pos hk total),
    show d*s.amount*(k*s.weight) = k*(d*(s.amount*s.weight)) by ac_rfl,
    show part*(k*s.total) = k*(part*s.total) by ac_rfl]
  exact ⟨Nat.eq_of_mul_eq_mul_left hk, congrArg (k*·)⟩

/-- If the first class carries one unit of valuation, the refinement that
clears its share also clears the other class, for any total and stock basis.
The two returned numerators conserve the stock basis in the refined units. -/
theorem unitAndRemainderAllocation_exact (total basis : Nat) (positive : 0 < total) :
    let refinedBasis := allocationFactor total basis * basis
    let first := refinedBasis / total
    allocateAmount refinedBasis 1 total = .ok first ∧
      allocateAmount refinedBasis (total - 1) total = .ok (first * (total - 1)) ∧
      first + first * (total - 1) = refinedBasis := by
  dsimp only
  let refined := allocationFactor total basis * basis
  let first := refined / total
  have product : first*total = refined := Nat.div_mul_cancel (allocationFactor_clears total basis)
  refine ⟨(allocateAmount_iff _ _ _ _ positive).2 (by simpa only [Nat.mul_one] using product.symm),
    (allocateAmount_iff _ _ _ _ positive).2 ?_, ?_⟩
  · change refined*(total-1) = (first*(total-1))*total
    rw [← product]
    ac_rfl
  · change first + first*(total-1) = refined
    calc
      first + first*(total-1) = first*(1+(total-1)) := by simp [Nat.mul_add]
      _ = refined := by rw [show 1+(total-1) = total by omega, product]

private def siteIntegral (s : MonetaryAllocationSite) (d : Nat) : Bool :=
  decide (s.total ∣ d * (s.amount*s.weight))

private theorem siteIntegral_mul (s : MonetaryAllocationSite) (d f : Nat)
    (h : siteIntegral s d = true) : siteIntegral s (d*f) = true := by
  simp only [siteIntegral, decide_eq_true_eq] at *
  obtain ⟨q, e⟩ := h
  exact ⟨q*f, by rw [show d*f*(s.amount*s.weight) = (d*(s.amount*s.weight))*f by ac_rfl,
    e, Nat.mul_assoc]⟩

private theorem siteRefinement (s : MonetaryAllocationSite) (d : Nat) (hd : 0 < d)
    (ht : 0 < s.total) (why : FormationReview) (h : scaledAllocation s d = .error why) :
    siteIntegral s d = false ∧ siteIntegral s (d*why.scaleFactor) = true := by
  let k := if s.monetaryWeights then d else 1
  have hk : 0 < k := by unfold k; split <;> omega
  have kt : 0 < k*s.total := Nat.mul_pos hk ht
  change allocateAmount (d*s.amount) (k*s.weight) (k*s.total) = .error why at h
  have numerator : d*s.amount*(k*s.weight) = k*(d*(s.amount*s.weight)) := by ac_rfl
  simp only [siteIntegral, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro integral
    obtain ⟨q, eq⟩ := integral
    have posted := (allocateAmount_iff (d*s.amount) (k*s.weight) (k*s.total) q kt).2
      (by rw [numerator, eq]; ac_rfl)
    rw [posted] at h
    cases h
  · by_cases zero : d*s.amount = 0
    · simp [allocateAmount, zero] at h
      cases h
    by_cases rem : d*s.amount*(k*s.weight) % (k*s.total) = 0
    · simp [allocateAmount, zero, Nat.ne_of_gt kt, rem] at h
      cases h
    simp [allocateAmount, zero, Nat.ne_of_gt kt, rem] at h
    cases h
    let f := allocationFactor (k*s.total) (d*s.amount*(k*s.weight))
    have clears := allocationFactor_clears (k*s.total) (d*s.amount*(k*s.weight))
    change k*s.total ∣ f*(d*s.amount*(k*s.weight)) at clears
    rw [show f*(d*s.amount*(k*s.weight)) = k*((d*f)*(s.amount*s.weight)) by ac_rfl] at clears
    exact Nat.dvd_of_mul_dvd_mul_left hk clears

/-- The two stock-class basis allocations in `finishSettlement` need at
most one monetary refinement. Either class's retry clears the other class
when their values sum to the total. Class identity and share counts do not
scale, and the two posted basis amounts add to the scaled aggregate basis. -/
theorem twoClassBasis_retry_clears (basis total d : Nat) (first second : IssuedClass)
    (hTotal : 0 < total) (hUnits : 0 < d) (hValues : first.value + second.value = total)
    (why : FormationReview)
    (failed : scaledAllocation ⟨basis, first.value, total, true⟩ d = .error why ∨
      scaledAllocation ⟨basis, second.value, total, true⟩ d = .error why) :
    let units := d * why.scaleFactor
    ∃ a b : Nat, a + b = units * basis ∧
      scaledAllocation ⟨basis, first.value, total, true⟩ units = .ok a ∧
      scaledAllocation ⟨basis, second.value, total, true⟩ units = .ok b ∧
      ([first, second].mapM fun c => do
        return (c.stockClass, c.shares,
          ← allocateAmount (units*basis) (units*c.value) (units*total))) =
        .ok [(first.stockClass, first.shares, a), (second.stockClass, second.shares, b)] := by
  dsimp only
  let units := d * why.scaleFactor
  have hFactor : 0 < why.scaleFactor := by
    rcases failed with failed | failed
    · exact Nat.lt_trans (by decide)
        (allocateAmount_error_refines (d*basis) (d*first.value) (d*total)
          (Nat.mul_pos hUnits hTotal) why failed)
    · exact Nat.lt_trans (by decide)
        (allocateAmount_error_refines (d*basis) (d*second.value) (d*total)
          (Nat.mul_pos hUnits hTotal) why failed)
  have hPositive : 0 < units * total := Nat.mul_pos (Nat.mul_pos hUnits hFactor) hTotal
  have complement (v w : Nat) (weights : v + w = total)
      (exactV : total ∣ units*(basis*v)) : total ∣ units*(basis*w) := by
    have all : total ∣ units*(basis*v) + units*(basis*w) := by
      rw [← Nat.mul_add, ← Nat.mul_add, weights, ← Nat.mul_assoc]
      exact Nat.dvd_mul_left _ _
    exact (Nat.dvd_add_iff_right exactV).mpr all
  have integrality : (total ∣ units*(basis*first.value)) ∧
      (total ∣ units*(basis*second.value)) := by
    rcases failed with failed | failed
    · have cleared := (siteRefinement ⟨basis, first.value, total, true⟩
        d hUnits hTotal why failed).2
      have exactFirst : total ∣ units*(basis*first.value) := of_decide_eq_true cleared
      exact ⟨exactFirst, complement first.value second.value hValues exactFirst⟩
    · have cleared := (siteRefinement ⟨basis, second.value, total, true⟩
        d hUnits hTotal why failed).2
      have exactSecond : total ∣ units*(basis*second.value) := of_decide_eq_true cleared
      exact ⟨complement second.value first.value (by rw [Nat.add_comm, hValues]) exactSecond,
        exactSecond⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := integrality
  have post {v part : Nat} (h : units*(basis*v) = total*part) :
      allocateAmount (units*basis) (units*v) (units*total) = .ok part :=
    (allocateAmount_iff _ _ _ _ hPositive).mpr (by
      calc
        units*basis*(units*v) = units*(units*(basis*v)) := by ac_rfl
        _ = part*(units*total) := by rw [h]; ac_rfl)
  have sum : a + b = units*basis := by
    apply Nat.eq_of_mul_eq_mul_left hTotal
    calc
      total*(a+b) = units*(basis*first.value) + units*(basis*second.value) := by
        rw [Nat.mul_add, ha, hb]
      _ = total*(units*basis) := by
        rw [← Nat.mul_add, ← Nat.mul_add, hValues]
        ac_rfl
  exact ⟨a, b, sum, post ha, post hb, by
    simp [List.mapM, List.mapM.loop, post ha, post hb, pure, bind, Except.bind, Except.pure, units]⟩

private def unfinished (sites : List MonetaryAllocationSite) (d : Nat) :=
  sites.filter (fun s => !siteIntegral s d)

private theorem unfinished_decreases (sites : List MonetaryAllocationSite) (d f : Nat)
    (s : MonetaryAllocationSite) (member : s ∈ sites) (before : siteIntegral s d = false)
    (after : siteIntegral s (d*f) = true) :
    (unfinished sites (d*f)).length < (unfinished sites d).length := by
  have eq : unfinished sites (d*f) = (unfinished sites d).filter (fun a => !siteIntegral a (d*f)) := by
    unfold unfinished
    rw [List.filter_filter]
    congr 1
    funext a
    cases h : siteIntegral a d
    · simp
    · simp [siteIntegral_mul a d f h]
  rw [eq, List.length_filter_lt_length_iff_exists]
  exact ⟨s, by simp [unfinished, member, before], by simp [after]⟩

/-- An allocation cover is local provenance for a retry, not a successful
execution or a bound on the number of retries. Each request for finer units
must come from a listed proportional allocation whose operands scale as stated. -/
def CoversAllocationRetries (x : Exchange) (sites : List MonetaryAllocationSite) : Prop :=
  ∀ d why, 0 < d → 1 < why.scaleFactor →
    assessFormation (if d == 1 then x else scaleExchange d x) = .error why →
    ∃ s ∈ sites, 0 < s.total ∧ scaledAllocation s d = .error why

private theorem refineUnits_covered (x : Exchange) (sites : List MonetaryAllocationSite)
    (cover : CoversAllocationRetries x sites) (fuel d : Nat) (positive : 0 < d)
    (room : (unfinished sites d).length ≤ fuel) :
    match refineUnits x d fuel with
    | .ok r => (0 < r.denominator ∧ d ∣ r.denominator) ∧
        assessFormation (if r.denominator == 1 then x else scaleExchange r.denominator x) = .ok r.result
    | .error why => why.scaleFactor ≤ 1 ∧
        ∃ e : Nat, 0 < e ∧ d ∣ e ∧
          assessFormation (if e == 1 then x else scaleExchange e x) = .error why := by
  induction fuel generalizing d with
  | zero =>
    rw [refineUnits]
    dsimp only
    cases h : assessFormation (if d == 1 then x else scaleExchange d x) with
    | ok ans =>
      exact ⟨⟨positive, Nat.dvd_refl _⟩, h⟩
    | error why =>
      dsimp only
      by_cases small : why.scaleFactor ≤ 1
      · rw [ite_eq_left small]
        exact ⟨small, d, positive, Nat.dvd_refl _, h⟩
      · obtain ⟨s, mem, total, failed⟩ := cover d why positive (by omega) h
        obtain ⟨before, after⟩ := siteRefinement s d positive total why failed
        have progress := unfinished_decreases sites d why.scaleFactor s mem before after
        omega
  | succ n ih =>
    rw [refineUnits]
    dsimp only
    cases h : assessFormation (if d == 1 then x else scaleExchange d x) with
    | ok ans =>
      exact ⟨⟨positive, Nat.dvd_refl _⟩, h⟩
    | error why =>
      dsimp only
      by_cases small : why.scaleFactor ≤ 1
      · rw [ite_eq_left small]
        exact ⟨small, d, positive, Nat.dvd_refl _, h⟩
      · obtain ⟨s, mem, total, failed⟩ := cover d why positive (by omega) h
        obtain ⟨before, after⟩ := siteRefinement s d positive total why failed
        have progress := unfinished_decreases sites d why.scaleFactor s mem before after
        let next := d * why.scaleFactor
        have nextPos : 0 < next := Nat.mul_pos positive (by omega)
        have nextDvd : d ∣ next := ⟨_, rfl⟩
        have nextRoom : (unfinished sites next).length ≤ n := by dsimp only [next]; omega
        rw [ite_eq_right small]
        have result := ih next nextPos nextRoom
        cases execution : refineUnits x next n with
        | ok r =>
          rw [execution] at result
          exact ⟨⟨result.1.1, Nat.dvd_trans nextDvd result.1.2⟩, result.2⟩
        | error issue =>
          rw [execution] at result
          obtain ⟨terminal, e, ePos, eDvd, evaluated⟩ := result
          exact ⟨terminal, e, ePos, Nat.dvd_trans nextDvd eDvd, evaluated⟩

/-- The reduced denominator divides precisely the unit scales at which the allocation is integral. -/
theorem minimumAllocatorScale (total numerator units : Nat) (positive : 0 < total) :
    total ∣ units * numerator ↔ allocationFactor total numerator ∣ units := by
  constructor
  · intro h
    let g := Nat.gcd total numerator
    have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ positive
    have ts : g * (total/g) = total :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left total numerator)
    have ns : g * (numerator/g) = numerator :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right total numerator)
    have h' : g*(total/g) ∣ g*(units*(numerator/g)) := by
      rw [ts, show g*(units*(numerator/g)) = units*(g*(numerator/g)) by ac_rfl, ns]
      exact h
    exact (Nat.coprime_div_gcd_div_gcd gpos).dvd_of_dvd_mul_right
      (Nat.dvd_of_mul_dvd_mul_left gpos h')
  · rintro ⟨q, eq⟩
    rw [eq, show allocationFactor total numerator*q*numerator =
      (allocationFactor total numerator*numerator)*q by ac_rfl]
    exact Nat.dvd_mul_right_of_dvd (allocationFactor_clears total numerator) _

/-- A new scale must preserve the old units and clear the site fraction. -/
theorem leastAfterSite (d total numerator u : Nat) (positive : 0 < total) :
    Nat.lcm d (allocationFactor total numerator) ∣ u ↔
      d ∣ u ∧ total ∣ u*numerator := by
  rw [Nat.lcm_dvd_iff, minimumAllocatorScale _ _ _ positive]

/-- A real retry chooses the least scale that preserves the previous denominator and clears this site. -/
theorem retryScaleIsLcm (s : MonetaryAllocationSite) (d : Nat)
    (hd : 0 < d) (ht : 0 < s.total) (why : FormationReview)
    (h : scaledAllocation s d = .error why) :
    d * why.scaleFactor = Nat.lcm d (allocationFactor s.total (s.amount*s.weight)) := by
  let k := if s.monetaryWeights then d else 1
  have hk : 0 < k := by unfold k; split <;> omega
  have kt : 0 < k*s.total := Nat.mul_pos hk ht
  change allocateAmount (d*s.amount) (k*s.weight) (k*s.total) = .error why at h
  have factor : why.scaleFactor =
      allocationFactor (k*s.total) (d*s.amount*(k*s.weight)) := by
    by_cases zero : d*s.amount = 0
    · simp [allocateAmount, zero] at h
      cases h
    by_cases exact : d*s.amount*(k*s.weight) % (k*s.total) = 0
    · simp [allocateAmount, zero, Nat.ne_of_gt kt, exact] at h
      cases h
    simp [allocateAmount, zero, Nat.ne_of_gt kt, exact] at h
    cases h
    rfl
  have expand (z : Nat) :
      s.total ∣ (d*z)*(s.amount*s.weight) ↔ why.scaleFactor ∣ z := by
    rw [factor, ← minimumAllocatorScale _ _ _ kt,
      show z*(d*s.amount*(k*s.weight)) = k*((d*z)*(s.amount*s.weight)) by ac_rfl]
    exact ⟨Nat.mul_dvd_mul_left k, Nat.dvd_of_mul_dvd_mul_left hk⟩
  have bothDivisibilities (u : Nat) :
      Nat.lcm d (allocationFactor s.total (s.amount*s.weight)) ∣ u ↔ d*why.scaleFactor ∣ u := by
    rw [leastAfterSite _ _ _ _ ht]
    constructor
    · rintro ⟨⟨z, rfl⟩, clears⟩
      exact Nat.mul_dvd_mul_left d ((expand z).1 clears)
    · rintro ⟨z, rfl⟩
      rw [Nat.mul_assoc]
      exact ⟨Nat.dvd_mul_right _ _, (expand _).2 (Nat.dvd_mul_right _ _)⟩
  exact Nat.dvd_antisymm ((bothDivisibilities _).1 (Nat.dvd_refl _)) ((bothDivisibilities _).2 (Nat.dvd_refl _))

private theorem refineUnits_dvd_clearing_scale (x : Exchange) (sites : List MonetaryAllocationSite)
    (cover : CoversAllocationRetries x sites) (u : Nat)
    (clears : ∀ s ∈ sites, s.total ∣ u*(s.amount*s.weight))
    (fuel d : Nat) (positive : 0 < d) (divides : d ∣ u) :
    match refineUnits x d fuel with
    | .ok result => result.denominator ∣ u
    | .error _ => True := by
  induction fuel generalizing d with
  | zero =>
    rw [refineUnits]
    dsimp only
    cases h : assessFormation (if d == 1 then x else scaleExchange d x) with
    | ok _ => exact divides
    | error why =>
      dsimp only
      by_cases small : why.scaleFactor ≤ 1
      · rw [ite_eq_left small]
        trivial
      · rw [ite_eq_right small]
        trivial
  | succ n ih =>
    rw [refineUnits]
    dsimp only
    cases h : assessFormation (if d == 1 then x else scaleExchange d x) with
    | ok _ => exact divides
    | error why =>
      dsimp only
      by_cases small : why.scaleFactor ≤ 1
      · rw [ite_eq_left small]
        trivial
      · rw [ite_eq_right small]
        obtain ⟨s, mem, total, failed⟩ := cover d why positive (by omega) h
        apply ih _ (Nat.mul_pos positive (by omega))
        rw [retryScaleIsLcm s d positive total why failed]
        exact (leastAfterSite _ _ _ _ total).2 ⟨divides, clears s mem⟩

/-- On any covered transaction the public evaluator never introduces a factor
absent from a common denominator of its allocation sites. -/
theorem assessExact_denominator_dvd_clearing_scale (x : Exchange) (sites : List MonetaryAllocationSite)
    (cover : CoversAllocationRetries x sites) (u : Nat)
    (clears : ∀ s ∈ sites, s.total ∣ u*(s.amount*s.weight)) (result : ExactFormation)
    (success : assessExact x = .ok result) : result.denominator ∣ u := by
  have bounded := refineUnits_dvd_clearing_scale x sites cover u clears (allocationRetryBudget x) 1
    (by decide) (Nat.one_dvd _)
  change refineUnits x 1 (allocationRetryBudget x) = .ok result at success
  rwa [success] at bounded

/-- A finite homogeneous allocation cover of the advertised size suffices
for the real public retry loop. Any returned error came from a scaled
formation assessment itself, rather than the loop's allocation budget. -/
theorem assessExact_covered (x : Exchange) (sites : List MonetaryAllocationSite)
    (cover : CoversAllocationRetries x sites)
    (room : sites.length ≤ allocationRetryBudget x) :
    match assessExact x with
    | .ok r => 0 < r.denominator ∧
        assessFormation (if r.denominator == 1 then x else scaleExchange r.denominator x) = .ok r.result
    | .error why => why.scaleFactor ≤ 1 ∧
        ∃ d : Nat, 0 < d ∧
          assessFormation (if d == 1 then x else scaleExchange d x) = .error why := by
  have counts : (unfinished sites 1).length ≤ allocationRetryBudget x :=
    Nat.le_trans (List.length_filter_le _ _) room
  have checked := refineUnits_covered x sites cover (allocationRetryBudget x) 1 (by decide) counts
  unfold assessExact
  cases h : refineUnits x 1 (allocationRetryBudget x) with
  | ok r =>
    rw [h] at checked
    exact ⟨checked.1.1, checked.2⟩
  | error why =>
    rw [h] at checked
    obtain ⟨terminal, d, positive, _, evaluated⟩ := checked
    exact ⟨terminal, d, positive, evaluated⟩

/-- Once all sites in a cover are integral, the formation evaluator cannot
request further refinement. This also applies to denominators reached by
an independent exact-arithmetic implementation. -/
theorem coveredAssessment_terminal (x : Exchange) (sites : List MonetaryAllocationSite)
    (cover : CoversAllocationRetries x sites) (d : Nat) (positive : 0 < d)
    (integral : ∀ s ∈ sites, s.total ∣ d*(s.amount*s.weight))
    (why : FormationReview)
    (evaluation : assessFormation (if d == 1 then x else scaleExchange d x) = .error why) :
    why.scaleFactor ≤ 1 := by
  apply Decidable.byContradiction
  intro retry
  obtain ⟨site, member, total, failed⟩ := cover d why positive (by omega) evaluation
  obtain ⟨part, eq⟩ := integral site member
  have posted := (scaledAllocation_iff site d part positive total).2
    (by simpa [Nat.mul_comm site.total part] using eq)
  rw [posted] at failed
  cases failed

/-- The product of the listed positive total weights supplies a common
denominator, even if different sites use different bases for their weights.
Every scaled assessment at these units is terminal with respect to arithmetic. -/
theorem coveredAssessment_has_terminal_units (x : Exchange) (sites : List MonetaryAllocationSite)
    (cover : CoversAllocationRetries x sites) (positive : ∀ s ∈ sites, 0 < s.total) :
    ∃ d : Nat, 0 < d ∧
      ∀ why, assessFormation (if d == 1 then x else scaleExchange d x) = .error why →
        why.scaleFactor ≤ 1 := by
  let totals := sites.map (·.total)
  have divisor {n : Nat} {ns : List Nat} (member : n ∈ ns) : n ∣ ns.prod := by
    induction ns with
    | nil => simp at member
    | cons m ms ih =>
      rcases List.mem_cons.mp member with rfl | rest
      · exact Nat.dvd_mul_right _ _
      · exact Nat.dvd_mul_left_of_dvd (ih rest) _
  have pos : 0 < totals.prod := by
    apply List.prod_pos_iff_forall_pos_nat.mpr
    intro n member
    obtain ⟨s, belongs, rfl⟩ := List.mem_map.mp member
    exact positive s belongs
  refine ⟨totals.prod, pos, fun why h => coveredAssessment_terminal x sites cover totals.prod pos ?_ why h⟩
  intro s member
  exact Nat.dvd_mul_right_of_dvd (divisor (List.mem_map_of_mem member)) _

/-- If the ordinary evaluator's only possible refinement requests are the
two class-basis allocations, the public evaluator needs at most one retry.
The cover is a separate provenance obligation on the selected exchange. -/
theorem assessExact_twoClassBasis_oneRetry (x : Exchange) (basis total : Nat)
    (first second : IssuedClass) (hTotal : 0 < total)
    (hValues : first.value + second.value = total) (room : 0 < allocationRetryBudget x)
    (cover : CoversAllocationRetries x
      [⟨basis, first.value, total, true⟩, ⟨basis, second.value, total, true⟩]) :
    assessExact x = refineUnits x 1 1 := by
  unfold assessExact
  obtain ⟨n, budget⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt room)
  rw [budget]
  rw [refineUnits]
  rw [refineUnits]
  cases initial : assessFormation x with
  | ok r => simp [initial]
  | error why =>
    by_cases terminal : why.scaleFactor ≤ 1
    · simp [initial, terminal, bind, Except.bind, throw] <;> rfl
    have retry : 1 < why.scaleFactor := Nat.lt_of_not_ge terminal
    obtain ⟨site, member, _, failed⟩ := cover 1 why (by decide) retry (by simpa using initial)
    have either : scaledAllocation ⟨basis, first.value, total, true⟩ 1 = .error why ∨
        scaledAllocation ⟨basis, second.value, total, true⟩ 1 = .error why := by
      rcases List.mem_cons.mp member with rfl | member
      · exact Or.inl failed
      · obtain rfl := List.mem_singleton.mp member
        exact Or.inr failed
    obtain ⟨a, b, _, clearedFirst, clearedSecond, _⟩ :=
      twoClassBasis_retry_clears basis total 1 first second hTotal (by decide) hValues why either
    simp only [Nat.one_mul] at clearedFirst clearedSecond
    simp only [beq_self_eq_true, ↓reduceIte, initial, terminal, Nat.one_mul]
    have finish : ∀ issue,
        assessFormation (if why.scaleFactor == 1 then x else scaleExchange why.scaleFactor x) =
          .error issue → issue.scaleFactor ≤ 1 := by
      intro issue after
      apply Decidable.byContradiction
      intro h
      obtain ⟨s, mem, _, err⟩ := cover why.scaleFactor issue (by omega) (by omega) after
      rcases List.mem_cons.mp mem with rfl | mem
      · rw [clearedFirst] at err
        cases err
      · obtain rfl := List.mem_singleton.mp mem
        rw [clearedSecond] at err
        cases err
    rw [refineUnits]
    rw [refineUnits]
    cases after : assessFormation (if why.scaleFactor == 1 then x else scaleExchange why.scaleFactor x) with
    | ok r =>
      rfl
    | error issue =>
      have done := finish issue after
      simp [done, bind, Except.bind, throw] <;> rfl

/-- After the court-share price is integral, allocating the underlying parcel's
basis to that price (plus creditor boot) has the stated original-unit ratio. -/
theorem courtProRataBasis_normalized
    (d issueFMV shares issued boot sourceFMV basis stock usedBasis : Nat)
    (hd : 0 < d) (hi : 0 < issued) (hv : 0 < sourceFMV)
    (stockPost : allocateAmount (d*issueFMV) shares issued = .ok stock) :
    allocateAmount (d*basis) (stock+d*boot) (d*sourceFMV) = .ok usedBasis ↔
      d*(basis*(issueFMV*shares+boot*issued)) = usedBasis*(issued*sourceFMV) := by
  have price := (allocateAmount_iff _ _ _ _ hi).1 stockPost
  have normalizedPrice : (stock+d*boot)*issued = d*(issueFMV*shares+boot*issued) := by
    rw [Nat.add_mul, ← price, Nat.mul_add]
    ac_rfl
  rw [allocateAmount_iff _ _ _ _ (Nat.mul_pos hd hv)]
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      d*(d*(basis*(issueFMV*shares+boot*issued))) =
          (d*basis)*(d*(issueFMV*shares+boot*issued)) := by ac_rfl
      _ = ((d*basis)*(stock+d*boot))*issued := by rw [← normalizedPrice]; ac_rfl
      _ = d*(usedBasis*(issued*sourceFMV)) := by rw [h]; ac_rfl
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hi
    calc
      issued*((d*basis)*(stock+d*boot)) =
          (d*basis)*((stock+d*boot)*issued) := by ac_rfl
      _ = d*(d*(basis*(issueFMV*shares+boot*issued))) := by rw [normalizedPrice]; ac_rfl
      _ = issued*(usedBasis*(d*sourceFMV)) := by rw [h]; ac_rfl

/-- A real second-stage retry has exactly the factor of the normalized
  original-input fraction, even though its price could be fractional at scale one. -/
theorem courtProRataBasis_retryFactor
    (d issueFMV shares issued boot sourceFMV basis stock : Nat)
    (hd : 0 < d) (hi : 0 < issued) (hv : 0 < sourceFMV)
    (stockPost : allocateAmount (d*issueFMV) shares issued = .ok stock) :
    allocationFactor (d*sourceFMV) ((d*basis)*(stock+d*boot)) =
      allocationFactor (issued*sourceFMV) (d*(basis*(issueFMV*shares+boot*issued))) := by
  have price := (allocateAmount_iff _ _ _ _ hi).1 stockPost
  have normalizedPrice : (stock+d*boot)*issued = d*(issueFMV*shares+boot*issued) := by
    rw [Nat.add_mul, ← price, Nat.mul_add]
    ac_rfl
  have factors (z : Nat) :
      allocationFactor (d*sourceFMV) ((d*basis)*(stock+d*boot)) ∣ z ↔
        allocationFactor (issued*sourceFMV) (d*(basis*(issueFMV*shares+boot*issued))) ∣ z := by
    rw [← minimumAllocatorScale _ _ z (Nat.mul_pos hd hv),
      ← minimumAllocatorScale _ _ z (Nat.mul_pos hi hv)]
    have cancelD : (d*sourceFMV) ∣ d*(z*basis*(stock+d*boot)) ↔
        sourceFMV ∣ z*basis*(stock+d*boot) :=
      ⟨Nat.dvd_of_mul_dvd_mul_left hd, Nat.mul_dvd_mul_left d⟩
    have insertIssued : (issued*sourceFMV) ∣ issued*(z*basis*(stock+d*boot)) ↔
        sourceFMV ∣ z*basis*(stock+d*boot) :=
      ⟨Nat.dvd_of_mul_dvd_mul_left hi, Nat.mul_dvd_mul_left issued⟩
    rw [show z*((d*basis)*(stock+d*boot)) = d*(z*basis*(stock+d*boot)) by ac_rfl,
      cancelD, ← insertIssued,
      show issued*(z*basis*(stock+d*boot)) =
          z*(d*(basis*(issueFMV*shares+boot*issued))) by
        calc
          _ = z*basis*((stock+d*boot)*issued) := by ac_rfl
          _ = _ := by rw [normalizedPrice]; ac_rfl]
  exact Nat.dvd_antisymm ((factors _).2 (Nat.dvd_refl _)) ((factors _).1 (Nat.dvd_refl _))

/-- Exactness of the two production allocations is equivalent to clearing
both fractions expressed in the input's monetary units. -/
theorem courtProRata_exact_iff
    (d issueFMV shares issued boot sourceFMV basis : Nat)
    (hd : 0 < d) (hi : 0 < issued) (hv : 0 < sourceFMV) :
    (∃ stock usedBasis, allocateAmount (d*issueFMV) shares issued = .ok stock ∧
      allocateAmount (d*basis) (stock+d*boot) (d*sourceFMV) = .ok usedBasis) ↔
      issued ∣ d*(issueFMV*shares) ∧
      issued*sourceFMV ∣ d*(basis*(issueFMV*shares+boot*issued)) := by
  constructor
  · rintro ⟨stock, usedBasis, stockPost, basisPost⟩
    refine ⟨⟨stock, ?_⟩, ⟨usedBasis, ?_⟩⟩
    · rw [← Nat.mul_assoc, Nat.mul_comm issued stock]
      exact (allocateAmount_iff _ _ _ _ hi).1 stockPost
    · rw [Nat.mul_comm (issued*sourceFMV) usedBasis]
      exact (courtProRataBasis_normalized _ _ _ _ _ _ _ _ _ hd hi hv stockPost).1 basisPost
  · rintro ⟨⟨stock, exactStock⟩, ⟨usedBasis, exactBasis⟩⟩
    have stockPost : allocateAmount (d*issueFMV) shares issued = .ok stock :=
      (allocateAmount_iff _ _ _ _ hi).2
        (by simpa only [Nat.mul_assoc, Nat.mul_comm issued stock] using exactStock)
    exact ⟨stock, usedBasis, stockPost,
      (courtProRataBasis_normalized _ _ _ _ _ _ _ _ _ hd hi hv stockPost).2
        (by simpa only [Nat.mul_comm (issued*sourceFMV) usedBasis] using exactBasis)⟩

/-- A scale clears both court allocations exactly when it is a multiple of
the least common multiple of the reduced original-unit denominators. -/
theorem courtProRata_minimumScale
    (d issueFMV shares issued boot sourceFMV basis : Nat)
    (hd : 0 < d) (hi : 0 < issued) (hv : 0 < sourceFMV) :
    (∃ stock usedBasis, allocateAmount (d*issueFMV) shares issued = .ok stock ∧
      allocateAmount (d*basis) (stock+d*boot) (d*sourceFMV) = .ok usedBasis) ↔
      Nat.lcm (allocationFactor issued (issueFMV*shares))
        (allocationFactor (issued*sourceFMV) (basis*(issueFMV*shares+boot*issued))) ∣ d := by
  rw [courtProRata_exact_iff _ _ _ _ _ _ _ hd hi hv, Nat.lcm_dvd_iff,
    minimumAllocatorScale _ _ _ hi, minimumAllocatorScale _ _ _ (Nat.mul_pos hi hv)]

#guard
  Nat.lcm (allocationFactor 499 20000) (allocationFactor (499*700) 20000) == 3493

/-- The public budget reserves two allocation retries for each declared
court payment, independently of its other transaction schedules. -/
theorem courtPayment_retryBudget (x : Exchange) (payment : CourtPayment)
    (recorded : payment ∈ x.courtPayments.getD []) : 2 ≤ allocationRetryBudget x := by
  have nonempty : 0 < (x.courtPayments.getD []).length := List.length_pos_of_mem recorded
  unfold allocationRetryBudget
  dsimp only
  omega

private theorem allocatorError_eq_of_factor
    (a w t b v u : Nat) (ht : 0 < t) (hu : 0 < u)
    (sameFactor : allocationFactor t (a*w) = allocationFactor u (b*v))
    (issue : FormationReview) (failed : allocateAmount a w t = .error issue) :
    allocateAmount b v u = .error issue := by
  have strict := allocateAmount_error_refines _ _ _ ht _ failed
  by_cases ha : a = 0
  · simp [allocateAmount,ha] at failed
    cases failed
  by_cases hm : a*w % t = 0
  · simp [allocateAmount,ha,Nat.ne_of_gt ht,hm] at failed
    cases failed
  simp [allocateAmount,ha,Nat.ne_of_gt ht,hm] at failed
  cases failed
  change 1 < allocationFactor t (a*w) at strict
  rw [sameFactor] at strict
  have inexact : b*v % u ≠ 0 := by
    intro integral
    have hd := Nat.dvd_of_mod_eq_zero integral
    have one := (minimumAllocatorScale u (b*v) 1 hu).1 (by simpa using hd)
    have bound : allocationFactor u (b*v) ≤ 1 := Nat.le_of_dvd (by decide) one
    omega
  have hb : b ≠ 0 := by
    intro zero
    simp [zero] at inexact
  simp [allocateAmount,hb,Nat.ne_of_gt hu,inexact,← sameFactor]
  rfl

/-- Normalize the actual second allocation error to the original-input site.
The first allocation must already have succeeded at the current scale. -/
theorem courtProRata_basisRetry_normalized
    (d issueFMV shares issued boot sourceFMV basis stock : Nat)
    (hd : 0 < d) (hi : 0 < issued) (hv : 0 < sourceFMV)
    (stockPost : allocateAmount (d*issueFMV) shares issued = .ok stock)
    (issue : FormationReview)
    (failed : allocateAmount (d*basis) (stock+d*boot) (d*sourceFMV) = .error issue) :
    scaledAllocation ⟨basis*(issueFMV*shares+boot*issued),1,issued*sourceFMV,false⟩ d =
      .error issue := by
  have factor := courtProRataBasis_retryFactor d issueFMV shares issued boot sourceFMV basis stock hd hi hv stockPost
  simpa [scaledAllocation] using
    allocatorError_eq_of_factor _ _ _ (d*(basis*(issueFMV*shares+boot*issued))) 1 _
      (Nat.mul_pos hd hv) (Nat.mul_pos hi hv) (by simpa only [Nat.mul_one] using factor) _ failed

/-- Narrow court route condition. The ordinary evaluator may validate or
return any terminal legal result, but any request for finer units must be
the price allocation or its dependent basis allocation for the given
payment. This hypothesis concerns source provenance, not termination or a
bound on the number of retries. Other payments, retained-formation
allocations, §356 shareholder allocations, and annual court-attribute
calculations require separate coverage whenever they can request a retry. -/
def CourtProRataRetrySource (x : Exchange)
    (issueFMV shares issued boot sourceFMV basis : Nat) : Prop :=
  ∀ d issue, 0 < d → 1 < issue.scaleFactor →
    assessFormation (if d == 1 then x else scaleExchange d x) = .error issue →
    (allocateAmount (d*issueFMV) shares issued = .error issue) ∨
    (∃ stock, allocateAmount (d*issueFMV) shares issued = .ok stock ∧
      allocateAmount (d*basis) (stock+d*boot) (d*sourceFMV) = .error issue)

/-- The normalizations construct an actual two-site cover of public retries
from the stated source condition. -/
theorem courtProRataRetry_cover (x : Exchange)
    (issueFMV shares issued boot sourceFMV basis : Nat)
    (hi : 0 < issued) (hv : 0 < sourceFMV)
    (source : CourtProRataRetrySource x issueFMV shares issued boot sourceFMV basis) :
    CoversAllocationRetries x
      [⟨issueFMV,shares,issued,false⟩,
       ⟨basis*(issueFMV*shares+boot*issued),1,issued*sourceFMV,false⟩] := by
  intro d issue hd refines result
  rcases source d issue hd refines result with price | ⟨stock, posted, failed⟩
  · exact ⟨⟨issueFMV,shares,issued,false⟩,by simp,hi,by simpa [scaledAllocation] using price⟩
  · exact ⟨⟨basis*(issueFMV*shares+boot*issued),1,issued*sourceFMV,false⟩,
      by simp,Nat.mul_pos hi hv,
      courtProRata_basisRetry_normalized _ _ _ _ _ _ _ _ hd hi hv posted _ failed⟩

/-- On the narrow court route, the real public evaluator's allocation budget
is sufficient. A legal or validation error, if any, is the result of an
assessment in explicit positive units, not an exhausted retry budget. -/
theorem assessExact_courtProRata_budget (x : Exchange) (payment : CourtPayment)
    (recorded : payment ∈ x.courtPayments.getD [])
    (issueFMV shares issued boot sourceFMV basis : Nat)
    (hi : 0 < issued) (hv : 0 < sourceFMV)
    (source : CourtProRataRetrySource x issueFMV shares issued boot sourceFMV basis) :
    match assessExact x with
    | .ok r => 0 < r.denominator ∧
        assessFormation (if r.denominator == 1 then x else scaleExchange r.denominator x) = .ok r.result
    | .error why => why.scaleFactor ≤ 1 ∧
        ∃ d : Nat, 0 < d ∧
          assessFormation (if d == 1 then x else scaleExchange d x) = .error why :=
  assessExact_covered x _ (courtProRataRetry_cover x _ _ _ _ _ _ hi hv source)
    (by simpa using courtPayment_retryBudget x payment recorded)

private theorem refineUnits_extraFuel_of_cover (x : Exchange) (sites : List MonetaryAllocationSite)
    (cover : CoversAllocationRetries x sites) (fuel extra d : Nat) (positive : 0 < d)
    (room : (unfinished sites d).length ≤ fuel) :
    refineUnits x d (fuel+extra) = refineUnits x d fuel := by
  induction fuel generalizing d with
  | zero =>
    rw [Nat.zero_add, refineUnits, refineUnits]
    cases h : assessFormation (if d == 1 then x else scaleExchange d x) with
    | ok r => rfl
    | error why =>
      by_cases small : why.scaleFactor ≤ 1
      · simp [small, bind, Except.bind, throw] <;> rfl
      · obtain ⟨s,mem,total,failed⟩ := cover d why positive (by omega) h
        obtain ⟨before,after⟩ := siteRefinement s d positive total why failed
        have progress := unfinished_decreases sites d why.scaleFactor s mem before after
        omega
  | succ n ih =>
    rw [Nat.succ_add, refineUnits, refineUnits]
    cases h : assessFormation (if d == 1 then x else scaleExchange d x) with
    | ok r => rfl
    | error why =>
      by_cases small : why.scaleFactor ≤ 1
      · simp [small, bind, Except.bind, throw] <;> rfl
      · obtain ⟨s,mem,total,failed⟩ := cover d why positive (by omega) h
        obtain ⟨before,after⟩ := siteRefinement s d positive total why failed
        have progress := unfinished_decreases sites d why.scaleFactor s mem before after
        have nextPos : 0 < d * why.scaleFactor := Nat.mul_pos positive (by omega)
        have nextRoom : (unfinished sites (d * why.scaleFactor)).length ≤ n := by omega
        simp only [small, ↓reduceIte]
        exact ih _ nextPos nextRoom

/-- All extra fuel beyond two retries is observationally unnecessary for the
two-site route, using the actual evaluator and the implemented budget. -/
theorem assessExact_courtProRata_twoRetries (x : Exchange) (payment : CourtPayment)
    (recorded : payment ∈ x.courtPayments.getD [])
    (issueFMV shares issued boot sourceFMV basis : Nat)
    (hi : 0 < issued) (hv : 0 < sourceFMV)
    (source : CourtProRataRetrySource x issueFMV shares issued boot sourceFMV basis) :
    assessExact x = refineUnits x 1 2 := by
  let sites : List MonetaryAllocationSite :=
    [⟨issueFMV,shares,issued,false⟩,
     ⟨basis*(issueFMV*shares+boot*issued),1,issued*sourceFMV,false⟩]
  let cover : CoversAllocationRetries x sites := courtProRataRetry_cover x _ _ _ _ _ _ hi hv source
  have room : (unfinished sites 1).length ≤ 2 := by
    exact Nat.le_trans (List.length_filter_le _ _) (by simp [sites])
  have budget := courtPayment_retryBudget x payment recorded
  have fuelEq : allocationRetryBudget x = 2+(allocationRetryBudget x-2) := by omega
  rw [assessExact, fuelEq]
  exact refineUnits_extraFuel_of_cover x sites cover 2 _ 1 (by decide) room

private theorem allocationFactor_eq_of_ratio (t n u m : Nat) (ht : 0 < t) (hu : 0 < u)
    (ratio : n*u = m*t) : allocationFactor t n = allocationFactor u m := by
  have same (d : Nat) : allocationFactor t n ∣ d ↔ allocationFactor u m ∣ d := by
    rw [← minimumAllocatorScale _ _ _ ht, ← minimumAllocatorScale _ _ _ hu]
    constructor
    · intro h
      apply Nat.dvd_of_mul_dvd_mul_left ht
      have lifted := Nat.mul_dvd_mul_left u h
      have eq : u*(d*n) = t*(d*m) := by
        calc
          _ = d*(n*u) := by ac_rfl
          _ = d*(m*t) := by rw [ratio]
          _ = _ := by ac_rfl
      rw [eq, Nat.mul_comm u t] at lifted
      exact lifted
    · intro h
      apply Nat.dvd_of_mul_dvd_mul_left hu
      have lifted := Nat.mul_dvd_mul_left t h
      have eq : t*(d*m) = u*(d*n) := by
        calc
          _ = d*(m*t) := by ac_rfl
          _ = d*(n*u) := by rw [ratio]
          _ = _ := by ac_rfl
      rw [eq, Nat.mul_comm t u] at lifted
      exact lifted
  exact Nat.dvd_antisymm ((same _).2 (Nat.dvd_refl _)) ((same _).1 (Nat.dvd_refl _))

private theorem complementaryFactors (s w d basis : Nat)
    (pos : 0 < d) (conserves : s+w = basis*d) :
    allocationFactor d s = allocationFactor d w := by
  have same (k : Nat) : allocationFactor d s ∣ k ↔ allocationFactor d w ∣ k := by
    rw [← minimumAllocatorScale _ _ _ pos, ← minimumAllocatorScale _ _ _ pos]
    have integral : d ∣ k*s+k*w := by
      rw [← Nat.mul_add,conserves, ← Nat.mul_assoc]
      exact Nat.dvd_mul_left _ _
    exact ⟨fun h => (Nat.dvd_add_iff_right h).2 integral,
      fun h => (Nat.dvd_add_iff_left h).2 integral⟩
  exact Nat.dvd_antisymm ((same _).2 (Nat.dvd_refl _)) ((same _).1 (Nat.dvd_refl _))

/-- The two numerators returned by the production security-basis allocator
share one reduced denominator, since their sum is integral. -/
theorem courtSecurityBases_sameRetryFactor (basis stock warrant : Nat) :
    let (s,w,d) := courtSecurityBases basis stock warrant
    allocationFactor d s = allocationFactor d w := by
  by_cases hz : warrant = 0
  · simp [courtSecurityBases,hz,allocationFactor]
  · have pos : 0 < stock+warrant := by omega
    simpa [courtSecurityBases,hz] using complementaryFactors (basis*stock) (basis*warrant)
      (stock+warrant) basis pos (by rw [Nat.mul_add])

/-- Either of the two basis conversions in the court posting yields the
same refinement error whenever it is inexact. -/
theorem courtSecurityBases_errorsAgree (basis stock warrant : Nat)
    (issue : FormationReview)
    (failed : let (s,_,d) := courtSecurityBases basis stock warrant
      allocateAmount s 1 d = .error issue) :
    let (_,w,d) := courtSecurityBases basis stock warrant
    allocateAmount w 1 d = .error issue := by
  by_cases hz : warrant = 0
  · have integral : allocateAmount basis 1 1 = .ok basis :=
      (allocateAmount_iff basis 1 1 basis (by decide)).2 rfl
    simp [courtSecurityBases,hz,integral] at failed
  · have pos : 0 < stock+warrant := by omega
    simp [courtSecurityBases,hz] at failed ⊢
    apply allocatorError_eq_of_factor _ _ _ _ _ _ pos pos _ issue failed
    simpa [courtSecurityBases,hz] using courtSecurityBases_sameRetryFactor basis stock warrant

/-- For one surrendered security with a warrant, normalize either actual
creditor basis conversion to a single original-input monetary site.
The holder basis may itself be a rational in original units, and the
stock-to-warrant ratio may come from an earlier allocation. -/
theorem courtSecurityRetry_normalized
    (d basis stock warrant basisNum basisDen commonWeight warrantWeight : Nat)
    (bd : 0 < basisDen) (wt : 0 < commonWeight+warrantWeight) (hw : 0 < warrant)
    (basisRatio : basis*basisDen = d*basisNum)
    (stockRatio : stock*(commonWeight+warrantWeight) = commonWeight*(stock+warrant))
    (issue : FormationReview)
    (failed : let (s,w,t) := courtSecurityBases basis stock warrant
      allocateAmount s 1 t = .error issue ∨ allocateAmount w 1 t = .error issue) :
    scaledAllocation ⟨basisNum*commonWeight,1,basisDen*(commonWeight+warrantWeight),false⟩ d =
      .error issue := by
  have pos : 0 < stock+warrant := by omega
  have equal : allocationFactor (stock+warrant) (basis*stock) =
      allocationFactor (basisDen*(commonWeight+warrantWeight)) (d*(basisNum*commonWeight)) := by
    apply allocationFactor_eq_of_ratio _ _ _ _ pos (Nat.mul_pos bd wt)
    calc
      _ = (basis*basisDen)*(stock*(commonWeight+warrantWeight)) := by ac_rfl
      _ = (d*basisNum)*(commonWeight*(stock+warrant)) := by rw [basisRatio,stockRatio]
      _ = _ := by ac_rfl
  simp [courtSecurityBases,Nat.ne_of_gt hw] at failed
  have commonError : allocateAmount (basis*stock) 1 (stock+warrant) = .error issue := by
    rcases failed with h | h
    · exact h
    · apply allocatorError_eq_of_factor _ _ _ _ _ _ pos pos _ issue h
      have common : allocationFactor (stock+warrant) (basis*stock) =
          allocationFactor (stock+warrant) (basis*warrant) := by
        simpa [courtSecurityBases,Nat.ne_of_gt hw] using
          courtSecurityBases_sameRetryFactor basis stock warrant
      simpa only [Nat.mul_one] using common.symm
  simpa [scaledAllocation] using
    allocatorError_eq_of_factor _ _ _ (d*(basisNum*commonWeight)) 1 _
      pos (Nat.mul_pos bd wt) (by simpa only [Nat.mul_one] using equal) _ commonError

/-- A real court record with an identified common-warrant asset schedule
contributes one budget slot beyond the two pro-rata slice allocations. -/
theorem courtPayment_warrantRetryBudget (x : Exchange) (payment : CourtPayment)
    (recorded : payment ∈ x.courtPayments.getD []) (warrant : payment.commonWarrantAssets.isSome) :
    3 ≤ allocationRetryBudget x := by
  have nonempty : 0 < (x.courtPayments.getD []).length := List.length_pos_of_mem recorded
  have witness : payment ∈ (x.courtPayments.getD []).filter (·.commonWarrantAssets.isSome) :=
    List.mem_filter.mpr ⟨recorded,warrant⟩
  have counted := List.length_pos_of_mem witness
  unfold allocationRetryBudget
  dsimp only
  omega

/-- Source condition for the pro-rata court payment plus its §356 warrant
basis posting. Apart from terminal legal/validation outcomes, all retry
errors must come from the two source-slice calls or the identified creditor
security. In the last case the original-unit security ratios have to match
the previously assessed basis and consideration at the current scale.
Other ledger, merger and annual-attribute calls require separate coverage. -/
def CourtProRataSecurityRetrySource (x : Exchange)
    (issueFMV shares issued boot sourceFMV sourceBasis basisNum basisDen commonWeight warrantWeight : Nat) : Prop :=
  ∀ d issue, 0 < d → 1 < issue.scaleFactor →
    assessFormation (if d == 1 then x else scaleExchange d x) = .error issue →
    (allocateAmount (d*issueFMV) shares issued = .error issue) ∨
    (∃ stock, allocateAmount (d*issueFMV) shares issued = .ok stock ∧
      allocateAmount (d*sourceBasis) (stock+d*boot) (d*sourceFMV) = .error issue) ∨
    (∃ basis stock warrant, 0 < warrant ∧
      basis*basisDen = d*basisNum ∧
      stock*(commonWeight+warrantWeight) = commonWeight*(stock+warrant) ∧
      let (s,w,t) := courtSecurityBases basis stock warrant
      allocateAmount s 1 t = .error issue ∨ allocateAmount w 1 t = .error issue)

theorem courtProRataSecurityRetry_cover (x : Exchange)
    (issueFMV shares issued boot sourceFMV sourceBasis basisNum basisDen commonWeight warrantWeight : Nat)
    (hi : 0 < issued) (hv : 0 < sourceFMV) (bd : 0 < basisDen) (wt : 0 < commonWeight+warrantWeight)
    (source : CourtProRataSecurityRetrySource x issueFMV shares issued boot sourceFMV sourceBasis
      basisNum basisDen commonWeight warrantWeight) :
    CoversAllocationRetries x
      [⟨issueFMV,shares,issued,false⟩,
       ⟨sourceBasis*(issueFMV*shares+boot*issued),1,issued*sourceFMV,false⟩,
       ⟨basisNum*commonWeight,1,basisDen*(commonWeight+warrantWeight),false⟩] := by
  intro d issue hd refines result
  rcases source d issue hd refines result with price | ⟨stock,posted,failed⟩ |
    ⟨basis,stock,warrant,hw,hBasis,hStock,failed⟩
  · exact ⟨⟨issueFMV,shares,issued,false⟩,by simp,hi,by simpa [scaledAllocation] using price⟩
  · exact ⟨⟨sourceBasis*(issueFMV*shares+boot*issued),1,issued*sourceFMV,false⟩,by simp,
      Nat.mul_pos hi hv, courtProRata_basisRetry_normalized _ _ _ _ _ _ _ _ hd hi hv posted _ failed⟩
  · exact ⟨⟨basisNum*commonWeight,1,basisDen*(commonWeight+warrantWeight),false⟩,by simp,
      Nat.mul_pos bd wt, courtSecurityRetry_normalized _ _ _ _ _ _ _ _ bd wt hw hBasis hStock _ failed⟩

/-- The pro-rata source price and basis use at most two refinements. The
complementary creditor stock and warrant basis pair needs at most one more.
The implemented budget contains those three slots for the recorded payment. -/
theorem assessExact_courtProRataSecurity_threeRetries (x : Exchange) (payment : CourtPayment)
    (recorded : payment ∈ x.courtPayments.getD []) (warrant : payment.commonWarrantAssets.isSome)
    (issueFMV shares issued boot sourceFMV sourceBasis basisNum basisDen commonWeight warrantWeight : Nat)
    (hi : 0 < issued) (hv : 0 < sourceFMV) (bd : 0 < basisDen) (wt : 0 < commonWeight+warrantWeight)
    (source : CourtProRataSecurityRetrySource x issueFMV shares issued boot sourceFMV sourceBasis
      basisNum basisDen commonWeight warrantWeight) :
    assessExact x = refineUnits x 1 3 := by
  let sites : List MonetaryAllocationSite :=
    [⟨issueFMV,shares,issued,false⟩,
     ⟨sourceBasis*(issueFMV*shares+boot*issued),1,issued*sourceFMV,false⟩,
     ⟨basisNum*commonWeight,1,basisDen*(commonWeight+warrantWeight),false⟩]
  let cover : CoversAllocationRetries x sites :=
    courtProRataSecurityRetry_cover x _ _ _ _ _ _ _ _ _ _ hi hv bd wt source
  have room : (unfinished sites 1).length ≤ 3 :=
    Nat.le_trans (List.length_filter_le _ _) (by simp [sites])
  have budget := courtPayment_warrantRetryBudget x payment recorded warrant
  have fuelEq : allocationRetryBudget x = 3+(allocationRetryBudget x-3) := by omega
  rw [assessExact, fuelEq]
  exact refineUnits_extraFuel_of_cover x sites cover 3 _ 1 (by decide) room

section
private def twoEqualClasses (price basis : Nat) : Exchange := {
  date := 20250630
  parties := [{
    id := 0
    lots := [⟨0,.operating 0,price+price,basis,true,20200101⟩]
    stockValue := price+price
    issuedClasses := [⟨0,1,price⟩,⟨1,1,price⟩]}]
  holdings := [⟨0,0,1,1⟩,⟨0,1,1,0⟩]}

private abbrev ClassAmounts := Nat × Nat × Nat × List (Nat × Nat × Nat)

private def projectClasses (result : FormationResult) : Option ClassAmounts := do
  let .qualified [row] := result | none
  let [lot] := row.lots | none
  let gain ← row.exchangeGain
  return (gain.total,lot.corporateBasis,row.aggregateStockBasis,row.stockClasses)

private def equalClassExpected (price basis : Nat) : Except FormationReview (Option ClassAmounts) := do
  let perClass ← allocateAmount basis price (price+price)
  return some (0,min basis (price+price),basis,[(0,1,perClass),(1,1,perClass)])

attribute [local cbv_eval] Nat.zero_sub Nat.sub_zero Nat.add_zero Nat.zero_add
attribute [local cbv_eval] Nat.mul_zero Nat.zero_mul
attribute [local cbv_opaque] Nat.sub Nat.beq allocateAmount
private theorem nilBoot (v basis : Nat) : bootGain v basis 0 = 0 := by simp [bootGain]
attribute [local cbv_eval] nilBoot

private theorem allocateSelf (a : Nat) : allocateAmount a a a = .ok a := by
  cases a with
  | zero => rfl
  | succ a => exact (allocateAmount_iff _ _ _ _ (Nat.zero_lt_succ _)).2 rfl

private theorem allocAll (a v : Nat) (hv : 0 < v) : allocateAmount a v v = .ok a :=
  (allocateAmount_iff _ _ _ _ hv).2 rfl
private theorem allocZero (w v : Nat) : allocateAmount 0 w v = .ok 0 := rfl
attribute [local cbv_eval] allocateSelf allocAll allocZero

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 2000 in
set_option maxHeartbeats 15000000 in
private theorem equalClasses_underlying (refined : Bool) (basis : Nat) :
    let price := if refined then 2 else 1
    (assessFormation (twoEqualClasses price basis)).map projectClasses = equalClassExpected price basis := by
  have cap₂ : basis - (basis - 2) = min basis 2 := by omega
  have cap₄ : basis - (basis - 4) = min basis 4 := by omega
  cases refined <;> unfold equalClassExpected <;> cbv <;>
    by_cases h₂ : basis ≤ 2 <;> by_cases h₄ : basis ≤ 4 <;>
    try omega
  all_goals
    have loss₂ : (0 < basis - 2) ↔ ¬ basis ≤ 2 := by omega
    have loss₄ : (0 < basis - 4) ↔ ¬ basis ≤ 4 := by omega
    simp [Nat.sub_eq_zero_iff_le, loss₂,loss₄,h₂,h₄,cap₂,cap₄,Nat.min_def]
    cbv
  all_goals
    cases h : allocateAmount basis 1 2 <;> cases k : allocateAmount basis 2 4
  all_goals
    try have r₂ := allocateAmount_error_refines _ _ _ (by decide) _ h
    try have r₄ := allocateAmount_error_refines _ _ _ (by decide) _ k
    simp_all [Except.bind,Except.map,Except.pure,pure,throw, Nat.ne_of_gt] <;> cbv <;>
      simp_all [Except.bind,Except.map,Except.pure,pure,throw, Nat.ne_of_gt] <;> cbv

private theorem twoEqualClasses_scaleTwo (basis : Nat) :
    scaleExchange 2 (twoEqualClasses 1 basis) = twoEqualClasses 2 (2*basis) := rfl

private theorem twoEqualClasses_budget (basis : Nat) :
    0 < allocationRetryBudget (twoEqualClasses 1 basis) := by
  change 0 < 13
  decide

/-- The actual production diagnostic when one unit is divided between two shares. -/
private def halfUnitRetry : FormationReview :=
  match h : allocateAmount 1 1 2 with
  | .error err => err
  | .ok _ => by
    have failed : (allocateAmount 1 1 2).isOk = false := rfl
    rw [h] at failed
    contradiction

private theorem firstClass_odd (basis : Nat) (odd : basis % 2 ≠ 0) :
    allocateAmount basis 1 2 =
      .error halfUnitRetry := by
  have positive : 0 < basis := by omega
  have g : Nat.gcd 2 basis = 1 := by
    have gd := Nat.gcd_dvd_left 2 basis
    have oneOrTwo : Nat.gcd 2 basis = 1 ∨ Nat.gcd 2 basis = 2 := by
      have gp := Nat.gcd_pos_of_pos_left basis (by decide : 0 < 2)
      have ge := Nat.le_of_dvd (by decide : 0 < 2) gd
      omega
    rcases oneOrTwo with h | h
    · exact h
    · have divisor := Nat.gcd_dvd_right 2 basis
      rw [h] at divisor
      exact False.elim (odd (Nat.mod_eq_zero_of_dvd divisor))
  have parity : basis % 2 = 1 := by omega
  simp [allocateAmount, Nat.ne_of_gt positive, parity, allocationFactor, g] <;> rfl

private def equalClassesExactAmounts (basis : Nat) :
    Except FormationReview (Nat × Option ClassAmounts) :=
  (assessExact (twoEqualClasses 1 basis)).map
    (fun r => (r.denominator,projectClasses r.result))

/-- For every adjusted basis, the real corporate formation evaluator
allocates basis evenly between two equally valued classes. An odd basis
causes one exact retry, including when the corporate loss cap applies. -/
theorem assessExact_equalClasses_symbolicBasis (basis : Nat) :
    let units := if basis % 2 = 0 then 1 else 2
    let perClass := units*basis/2
    equalClassesExactAmounts basis =
      .ok (units,some (0,units*min basis 2,units*basis,[(0,1,perClass),(1,1,perClass)])) := by
  have initial := equalClasses_underlying false basis
  have retry := equalClasses_underlying true (2*basis)
  dsimp only at initial retry
  by_cases even : basis % 2 = 0
  · have half : allocateAmount basis 1 2 = .ok (basis/2) :=
      (allocateAmount_iff _ _ _ _ (by decide)).2
        (by simpa [Nat.mul_comm] using (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)).symm)
    have terminal : (assessFormation (twoEqualClasses 1 basis)).map projectClasses =
        .ok (some (0,min basis 2,basis,[(0,1,basis/2),(1,1,basis/2)])) := by
      simpa [equalClassExpected,half,bind,Except.bind,Except.pure,pure] using initial
    unfold equalClassesExactAmounts assessExact
    rw [refineUnits]
    cases assessed : assessFormation (twoEqualClasses 1 basis) with
    | error err => simp [assessed,Except.map] at terminal
    | ok result =>
      simp [assessed,Except.map] at terminal
      simp [assessed,terminal,even,Except.map,pure,Except.pure]
  · let issue := halfUnitRetry
    have failed : (assessFormation (twoEqualClasses 1 basis)).map projectClasses = .error issue := by
      simpa [equalClassExpected,firstClass_odd basis even,issue,bind,Except.bind,Except.pure,pure,Except.map]
        using initial
    have retryNeeded : assessFormation (twoEqualClasses 1 basis) = .error issue := by
      cases h : assessFormation (twoEqualClasses 1 basis) <;> simp_all [Except.map]
    have exactHalf : allocateAmount (2*basis) 2 4 = .ok basis :=
      (allocateAmount_iff _ _ _ _ (by decide)).2 (by omega)
    have terminal : (assessFormation (twoEqualClasses 2 (2*basis))).map projectClasses =
        .ok (some (0,min (2*basis) 4,2*basis,[(0,1,basis),(1,1,basis)])) := by
      simpa [equalClassExpected,exactHalf,bind,Except.bind,Except.pure,pure,Except.map]
        using retry
    obtain ⟨rest, budget⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (twoEqualClasses_budget basis))
    unfold equalClassesExactAmounts assessExact
    rw [budget,refineUnits]
    have factor : issue.scaleFactor = 2 := rfl
    simp [retryNeeded,factor]
    rw [refineUnits]
    simp [twoEqualClasses_scaleTwo]
    cases assessed : assessFormation (twoEqualClasses 2 (2*basis)) with
    | error err => simp [assessed,Except.map] at terminal
    | ok result =>
      simp [assessed,Except.map] at terminal
      have corporate : min (2*basis) 4 = 2*min basis 2 := by omega
      simp [assessed,terminal,even,corporate,Except.map,Except.pure,pure]

end

end Legal.USTax.Corporate
