; ModuleID = 'reset_once_terminates.c'
source_filename = "reset_once_terminates.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @count(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
  br label %3, !dbg !22

3:                                                ; preds = %6, %1
  %4 = load i32, ptr @x, align 4, !dbg !23
  %5 = icmp slt i32 %4, 10, !dbg !24
  br i1 %5, label %6, label %9, !dbg !22

6:                                                ; preds = %3
  %7 = load i32, ptr @x, align 4, !dbg !25
  %8 = add nsw i32 %7, 1, !dbg !27
  store i32 %8, ptr @x, align 4, !dbg !28
  br label %3, !dbg !22, !llvm.loop !29

9:                                                ; preds = %3
  ret ptr null, !dbg !31
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @reset(ptr noundef %0) #0 !dbg !32 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !33, !DIExpression(), !34)
  store i32 0, ptr @x, align 4, !dbg !35
  ret ptr null, !dbg !36
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !37 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !40, !DIExpression(), !44)
    #dbg_declare(ptr %3, !45, !DIExpression(), !46)
  %4 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @count, ptr noundef null) #3, !dbg !47
  %5 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @reset, ptr noundef null) #3, !dbg !48
  %6 = load i32, ptr %2, align 4, !dbg !49
  %7 = call i32 @pthread_join(i32 noundef %6, ptr noundef null), !dbg !50
  %8 = load i32, ptr %3, align 4, !dbg !51
  %9 = call i32 @pthread_join(i32 noundef %8, ptr noundef null), !dbg !52
  ret i32 0, !dbg !53
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i32 noundef, ptr noundef) #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 6, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "reset_once_terminates.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "33bb7bb9610f15a5e03341b5d9a124c5")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!15 = distinct !DISubprogram(name: "count", scope: !3, file: !3, line: 7, type: !16, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "a", arg: 1, scope: !15, file: !3, line: 7, type: !18)
!21 = !DILocation(line: 7, column: 19, scope: !15)
!22 = !DILocation(line: 8, column: 3, scope: !15)
!23 = !DILocation(line: 8, column: 10, scope: !15)
!24 = !DILocation(line: 8, column: 12, scope: !15)
!25 = !DILocation(line: 9, column: 9, scope: !26)
!26 = distinct !DILexicalBlock(scope: !15, file: !3, line: 8, column: 18)
!27 = !DILocation(line: 9, column: 11, scope: !26)
!28 = !DILocation(line: 9, column: 7, scope: !26)
!29 = distinct !{!29, !22, !30}
!30 = !DILocation(line: 10, column: 3, scope: !15)
!31 = !DILocation(line: 11, column: 3, scope: !15)
!32 = distinct !DISubprogram(name: "reset", scope: !3, file: !3, line: 13, type: !16, scopeLine: 13, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!33 = !DILocalVariable(name: "a", arg: 1, scope: !32, file: !3, line: 13, type: !18)
!34 = !DILocation(line: 13, column: 19, scope: !32)
!35 = !DILocation(line: 14, column: 5, scope: !32)
!36 = !DILocation(line: 15, column: 3, scope: !32)
!37 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 17, type: !38, scopeLine: 17, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!38 = !DISubroutineType(types: !39)
!39 = !{!5}
!40 = !DILocalVariable(name: "t1", scope: !37, file: !3, line: 18, type: !41)
!41 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !42, line: 27, baseType: !43)
!42 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!43 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!44 = !DILocation(line: 18, column: 13, scope: !37)
!45 = !DILocalVariable(name: "t2", scope: !37, file: !3, line: 18, type: !41)
!46 = !DILocation(line: 18, column: 17, scope: !37)
!47 = !DILocation(line: 19, column: 3, scope: !37)
!48 = !DILocation(line: 20, column: 3, scope: !37)
!49 = !DILocation(line: 21, column: 16, scope: !37)
!50 = !DILocation(line: 21, column: 3, scope: !37)
!51 = !DILocation(line: 22, column: 16, scope: !37)
!52 = !DILocation(line: 22, column: 3, scope: !37)
!53 = !DILocation(line: 23, column: 3, scope: !37)
